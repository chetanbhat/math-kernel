//! TypeScript-like surface syntax frontend.
//!
//! This module parses the notation defined in `TYPESCRIPT_SYNTAX.md` and
//! desugars it to the [`RawTerm`]/[`RawDecl`] AST the elaborator consumes
//! (the same shapes a removed Lisp frontend once produced). Everything
//! after this module — elaboration, tactics, kernel checking — is shared.
//!
//! # Why desugar instead of a second elaborator
//!
//! The tactics in `syntax.rs` match on `RawTerm` shapes (`induction`,
//! `cases`, `rw`, `calc`, ...). Reimplementing them would risk diverging
//! from the trust boundary. Desugaring keeps one elaborator: this module
//! only decides *which legacy list* a TypeScript-like phrase denotes.
//! Arity and shape errors therefore still come from the existing
//! `usage: ...` strings.
//!
//! # Slots: types versus terms
//!
//! `(x: A) => e` denotes `pi` in a *type slot* (declaration annotations,
//! binder annotations, `have` types, `obtain` types, the `change` goal) and
//! `lam` (all binders annotated) or an `intro` chain (all binders bare) in
//! a *term slot* (everywhere else). Mixed annotated/bare binders are
//! rejected. `pi(...)`/`lam(...)` escapes force either reading anywhere.

use crate::syntax::{RawDecl, RawTerm, MAX_SYNTAX_DEPTH};

#[derive(Clone, Debug, PartialEq)]
enum Tok {
    Ident(String),
    Num(String),
    LParen,
    RParen,
    LBrace,
    RBrace,
    Colon,
    Semi,
    Comma,
    Eq,
    Arrow,
}

fn is_ident_start(c: char) -> bool {
    // Leading `-`/`+` mirror the legacy atom liberality (`(Sort -1)` must
    // parse so the shared elaborator reports its `usage` error). A `+`
    // directly before a digit still lexes as a number, like `u64` parsing.
    matches!(c, 'A'..='Z' | 'a'..='z' | '_' | '.' | '\'' | '?' | '!' | '-' | '+')
}
fn is_ident_continue(c: char) -> bool {
    is_ident_start(c) || c.is_ascii_digit() || c == '+' || c == '-'
}

fn lex(src: &str) -> Result<Vec<Tok>, String> {
    let mut toks = Vec::new();
    let chars: Vec<char> = src.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        if c.is_whitespace() {
            i += 1;
        } else if c == '/' && i + 1 < chars.len() && chars[i + 1] == '/' {
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
            }
        } else if c == '/' && i + 1 < chars.len() && chars[i + 1] == '*' {
            i += 2;
            let mut closed = false;
            while i + 1 < chars.len() {
                if chars[i] == '*' && chars[i + 1] == '/' {
                    closed = true;
                    i += 2;
                    break;
                }
                i += 1;
            }
            if !closed {
                return Err("unterminated `/*` comment".to_string());
            }
        } else if c == '(' {
            toks.push(Tok::LParen);
            i += 1;
        } else if c == ')' {
            toks.push(Tok::RParen);
            i += 1;
        } else if c == '{' {
            toks.push(Tok::LBrace);
            i += 1;
        } else if c == '}' {
            toks.push(Tok::RBrace);
            i += 1;
        } else if c == ':' {
            toks.push(Tok::Colon);
            i += 1;
        } else if c == ';' {
            toks.push(Tok::Semi);
            i += 1;
        } else if c == ',' {
            toks.push(Tok::Comma);
            i += 1;
        } else if c == '=' {
            if i + 1 < chars.len() && chars[i + 1] == '>' {
                toks.push(Tok::Arrow);
                i += 2;
            } else {
                toks.push(Tok::Eq);
                i += 1;
            }
        } else if c.is_ascii_digit() || (c == '+' && i + 1 < chars.len() && chars[i + 1].is_ascii_digit())
        {
            let mut text = String::new();
            if c == '+' {
                text.push('+');
                i += 1;
            }
            while i < chars.len() && chars[i].is_ascii_digit() {
                text.push(chars[i]);
                i += 1;
            }
            toks.push(Tok::Num(text));
        } else if is_ident_start(c) {
            let mut text = String::new();
            while i < chars.len() && is_ident_continue(chars[i]) {
                text.push(chars[i]);
                i += 1;
            }
            toks.push(Tok::Ident(text));
        } else {
            return Err(format!("unexpected character `{c}`"));
        }
    }
    Ok(toks)
}

/// Map a TypeScript-side call head to its legacy list head. Nine legacy
/// heads contain `-` or `_`, which are not usable (or not idiomatic) in
/// call position, so they are renamed here and nowhere else. Every other
/// head — core forms, tactics, user constants — is spelled identically.
fn renamed(head: &str) -> &str {
    match head {
        "strongInduction" => "strong_induction",
        "byCases" => "by_cases",
        "byContra" => "by_contra",
        "rewriteRhs" => "rewrite-rhs",
        "rwRhs" => "rw-rhs",
        "rwIn" => "rw-in",
        "simpIn" => "simp-in",
        "simpAll" => "simp_all",
        "normNum" => "norm_num",
        _ => head,
    }
}

fn atom(text: &str) -> RawTerm {
    RawTerm::Atom(text.to_string())
}

fn head_list(head: &str, args: Vec<RawTerm>) -> RawTerm {
    let mut items = Vec::with_capacity(args.len() + 1);
    items.push(atom(head));
    items.extend(args);
    RawTerm::List(items)
}

fn binder_block(name: String, ty: RawTerm) -> RawTerm {
    RawTerm::List(vec![atom(&name), atom(":"), ty])
}

/// Type slot versus term slot: decides what `(x: A) => e` denotes.
#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Type,
    Term,
}

struct Parser {
    toks: Vec<Tok>,
    pos: usize,
}

impl Parser {
    fn peek(&self) -> Option<&Tok> {
        self.toks.get(self.pos)
    }

    fn peek2(&self) -> Option<&Tok> {
        self.toks.get(self.pos + 1)
    }

    fn next(&mut self) -> Result<Tok, String> {
        let t = self.toks.get(self.pos).cloned();
        self.pos += 1;
        t.ok_or_else(|| "unexpected end of input".to_string())
    }

    fn expect(&mut self, want: Tok, msg: &str) -> Result<(), String> {
        match self.next()? {
            t if std::mem::discriminant(&t) == std::mem::discriminant(&want) => Ok(()),
            _ => Err(msg.to_string()),
        }
    }

    fn parse_name(&mut self) -> Result<String, String> {
        match self.next()? {
            Tok::Ident(name) => Ok(name),
            _ => Err("expected a name".to_string()),
        }
    }

    /// Token-level lookahead: is the upcoming `( ... ) =>` an arrow?
    /// Binder annotations are skipped with balanced-delimiter counting, so
    /// this never fails on valid input; validity is enforced on the real
    /// parse that follows.
    fn peek_is_arrow(&self) -> bool {
        if !matches!(self.peek(), Some(Tok::LParen)) {
            return false;
        }
        let mut j = self.pos + 1;
        // Empty parens are never an arrow.
        if matches!(self.toks.get(j), Some(Tok::RParen)) {
            return false;
        }
        loop {
            match self.toks.get(j) {
                Some(Tok::Ident(_)) => {
                    j += 1;
                }
                _ => return false,
            }
            // Optional `: ANN` with balanced skipping.
            if matches!(self.toks.get(j), Some(Tok::Colon)) {
                j += 1;
                let mut paren = 0i32;
                let mut brace = 0i32;
                loop {
                    match self.toks.get(j) {
                        None => return false,
                        Some(Tok::LParen) => {
                            paren += 1;
                            j += 1;
                        }
                        Some(Tok::RParen) if paren > 0 => {
                            paren -= 1;
                            j += 1;
                        }
                        Some(Tok::LBrace) => {
                            brace += 1;
                            j += 1;
                        }
                        Some(Tok::RBrace) if brace > 0 => {
                            brace -= 1;
                            j += 1;
                        }
                        Some(Tok::Comma) | Some(Tok::RParen) | Some(Tok::RBrace)
                            if paren == 0 && brace == 0 =>
                        {
                            break;
                        }
                        _ => {
                            j += 1;
                        }
                    }
                }
            }
            match self.toks.get(j) {
                Some(Tok::Comma) => {
                    j += 1;
                }
                Some(Tok::RParen) => {
                    return matches!(self.toks.get(j + 1), Some(Tok::Arrow));
                }
                _ => return false,
            }
        }
    }

    /// Parse `(b1, b2, ...) =>` after the callee-specific prefix. Annotations
    /// elaborate in a type slot. Returns the binders; the caller parses the
    /// body. Errors (not backtracking): the caller committed to an arrow.
    fn parse_binders(&mut self, depth: usize, what: &str) -> Result<Vec<(String, Option<RawTerm>)>, String> {
        if depth > MAX_SYNTAX_DEPTH {
            return Err("maximum nesting depth exceeded".to_string());
        }
        self.expect(Tok::LParen, &format!("{what} needs a binder list"))?;
        let mut binders = Vec::new();
        if matches!(self.peek(), Some(Tok::RParen)) {
            return Err(format!("{what} needs at least one binder"));
        }
        loop {
            let name = self.parse_name()?;
            let ann = if matches!(self.peek(), Some(Tok::Colon)) {
                self.next()?;
                Some(self.parse_expr(Mode::Type, depth + 1)?)
            } else {
                None
            };
            binders.push((name, ann));
            match self.peek() {
                Some(Tok::Comma) => {
                    self.next()?;
                }
                Some(Tok::RParen) => {
                    self.next()?;
                    break;
                }
                _ => return Err(format!("{what} needs `(binders) => body`")),
            }
        }
        self.expect(Tok::Arrow, &format!("{what} needs `(binders) => body`"))?;
        Ok(binders)
    }

    fn parse_object(&mut self, depth: usize) -> Result<Vec<(String, RawTerm)>, String> {
        if depth > MAX_SYNTAX_DEPTH {
            return Err("maximum nesting depth exceeded".to_string());
        }
        self.expect(Tok::LBrace, "expected `{`")?;
        let mut fields = Vec::new();
        loop {
            match self.peek() {
                None => return Err("unclosed `{`".to_string()),
                Some(Tok::RBrace) => {
                    self.next()?;
                    break;
                }
                _ => {}
            }
            let key = self.parse_name()?;
            self.expect(Tok::Colon, "expected `:` after the field name")?;
            let value = self.parse_expr(Mode::Term, depth + 1)?;
            if fields.iter().any(|(k, _)| k == &key) {
                return Err(format!("duplicate field `{key}`"));
            }
            fields.push((key, value));
            if matches!(self.peek(), Some(Tok::Comma)) {
                self.next()?;
            }
        }
        if fields.is_empty() {
            return Err("expected at least one field `name: value`".to_string());
        }
        Ok(fields)
    }

    /// Parse one expression in the given slot. Numbers become atoms (the
    /// shared elaborator validates the literal cap, exactly like legacy).
    fn parse_expr(&mut self, mode: Mode, depth: usize) -> Result<RawTerm, String> {
        if depth > MAX_SYNTAX_DEPTH {
            return Err("maximum nesting depth exceeded".to_string());
        }
        let mut func = match self.peek().cloned() {
            Some(Tok::LParen) => {
                if self.peek_is_arrow() {
                    self.parse_arrow(mode, depth)?
                } else {
                    self.next()?;
                    let mut items = Vec::new();
                    loop {
                        match self.peek() {
                            None => return Err("unclosed `(`".to_string()),
                            Some(Tok::RParen) => {
                                self.next()?;
                                break;
                            }
                            _ => {
                                items.push(self.parse_expr(Mode::Term, depth + 1)?);
                                if matches!(self.peek(), Some(Tok::Comma)) {
                                    self.next()?;
                                }
                            }
                        }
                    }
                    if items.is_empty() {
                        return Err("empty `( )` is not a term".to_string());
                    }
                    RawTerm::List(items)
                }
            }
            Some(Tok::Ident(name)) if name == "let" && matches!(self.peek2(), Some(Tok::Ident(_))) => {
                self.next()?;
                let var = self.parse_name()?;
                self.expect(Tok::Colon, "expected `:` after the `let` name")?;
                let ty = self.parse_expr(Mode::Type, depth + 1)?;
                self.expect(Tok::Eq, "expected `=` after the `let` type")?;
                let val = self.parse_expr(Mode::Term, depth + 1)?;
                self.expect(Tok::Semi, "expected `;` after the `let` value")?;
                let body = self.parse_expr(mode, depth + 1)?;
                RawTerm::List(vec![
                    atom("let"),
                    RawTerm::List(vec![atom(&var), atom(":"), ty, atom(":="), val]),
                    body,
                ])
            }
            Some(Tok::Ident(name)) => {
                self.next()?;
                atom(&name)
            }
            Some(Tok::Num(digits)) => {
                self.next()?;
                atom(&digits)
            }
            Some(Tok::LBrace) => {
                return Err("object literals are only valid as induction/cases arguments".to_string());
            }
            _ => return Err("expected a term".to_string()),
        };
        // Postfix calls: `f(a)(b)`, `(t)(a)`, arrow results applied, etc.
        while matches!(self.peek(), Some(Tok::LParen)) {
            let callee = match &func {
                RawTerm::Atom(head) => Some(head.clone()),
                _ => None,
            };
            match callee.as_deref() {
                Some("have") => func = self.parse_have(depth)?,
                Some("obtain") => func = self.parse_obtain(depth)?,
                Some("Sigma") | Some("Prop.Forall") | Some("Prop.Exists") => {
                    func = self.parse_binder_call(&callee.unwrap(), depth)?
                }
                Some("pi") | Some("lam") => func = self.parse_escape(&callee.unwrap(), depth)?,
                Some("change") => func = self.parse_change(depth)?,
                Some("induction") => func = self.parse_induction(depth)?,
                Some("cases") | Some("casesEq") => func = self.parse_cases(&callee.unwrap(), depth)?,
                _ => {
                    self.next()?;
                    // Placeholder; the head is fixed up once the arity is
                    // known (see below).
                    let mut items = vec![func];
                    loop {
                        match self.peek() {
                            None => return Err("unclosed `(`".to_string()),
                            Some(Tok::RParen) => {
                                self.next()?;
                                break;
                            }
                            _ => {
                                items.push(self.parse_expr(Mode::Term, depth + 1)?);
                                if matches!(self.peek(), Some(Tok::Comma)) {
                                    self.next()?;
                                }
                            }
                        }
                    }
                    // The corpus proves theorems *named* `strongInduction`
                    // and applies them with two arguments, while the tactic
                    // takes exactly one: keep the constant for non-tactic
                    // arities so both readings round-trip.
                    let new_head = match &items[0] {
                        RawTerm::Atom(h) if h == "strongInduction" && items.len() != 2 => None,
                        RawTerm::Atom(h) => Some(atom(renamed(h))),
                        _ => None,
                    };
                    if let Some(head) = new_head {
                        items[0] = head;
                    }
                    func = RawTerm::List(items);
                }
            }
        }
        Ok(func)
    }

    /// When a single-binder arrow's body is an induction over its own
    /// binder — `(n: Nat) => induction(n, ...)` — the arrow fuses into the
    /// universal induction form. A `lam` reading would leave the target as
    /// a scope-only variable, but local induction needs a fact (which is
    /// why the legacy corpus writes `(intro (induction n ...))`); the
    /// legacy universal `(induction BASE STEP)` / `(cases ...)` /
    /// `(strong_induction STEP)` forms expect exactly the outer universal
    /// goal, so dropping the arrow is semantics-preserving by
    /// construction. Anything else keeps the `lam`/`intro` reading below.
    fn fuse_arrow_induction(binder: &str, body: RawTerm) -> Option<RawTerm> {
        match &body {
            RawTerm::List(items) if items.len() >= 2 => {
                let head = match &items[0] {
                    RawTerm::Atom(h) => h.as_str(),
                    _ => return None,
                };
                match head {
                    "induction" | "cases" => match &items[1] {
                        RawTerm::Atom(target) if target == binder => {
                            let mut fused = vec![items[0].clone()];
                            fused.extend(items[2..].iter().cloned());
                            Some(RawTerm::List(fused))
                        }
                        _ => None,
                    },
                    "strong_induction" => Some(body),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// Parse `(binders) => body` when `peek_is_arrow` already succeeded.
    fn parse_arrow(&mut self, mode: Mode, depth: usize) -> Result<RawTerm, String> {
        let binders = self.parse_binders(depth, "arrow")?;
        let body = self.parse_expr(mode, depth + 1)?;
        if mode == Mode::Term && binders.len() == 1 {
            if let Some(fused) = Self::fuse_arrow_induction(&binders[0].0, body.clone()) {
                return Ok(fused);
            }
        }
        match mode {
            Mode::Type => {
                let mut term = body;
                for (name, ann) in binders.into_iter().rev() {
                    let ty = ann.ok_or_else(|| "type arrows need annotations `(x: A) => B`".to_string())?;
                    term = RawTerm::List(vec![atom("pi"), binder_block(name, ty), term]);
                }
                Ok(term)
            }
            Mode::Term => {
                if binders.iter().all(|(_, ann)| ann.is_some()) {
                    let mut term = body;
                    for (name, ann) in binders.into_iter().rev() {
                        term = RawTerm::List(vec![atom("lam"), binder_block(name, ann.unwrap()), term]);
                    }
                    Ok(term)
                } else if binders.iter().all(|(_, ann)| ann.is_none()) {
                    let mut term = body;
                    for (name, _) in binders.into_iter().rev() {
                        term = head_list("intro", vec![atom(&name), term]);
                    }
                    Ok(term)
                } else {
                    Err("arrow binders must be either all annotated or all bare".to_string())
                }
            }
        }
    }

    /// `have(x: T, proof, body)` or `have(x = v, body)`.
    fn parse_have(&mut self, depth: usize) -> Result<RawTerm, String> {
        self.expect(Tok::LParen, "expected `(` after `have`")?;
        let checkpoint = self.pos;
        let name = match self.next()? {
            Tok::Ident(n) => n,
            _ => return Err("usage: have(x: T, proof, body) or have(x = v, body)".to_string()),
        };
        if matches!(self.peek(), Some(Tok::Colon)) {
            self.next()?;
            let ty = self.parse_expr(Mode::Type, depth + 1)?;
            self.expect(Tok::Comma, "usage: have(x: T, proof, body) or have(x = v, body)")?;
            let proof = self.parse_expr(Mode::Term, depth + 1)?;
            self.expect(Tok::Comma, "usage: have(x: T, proof, body) or have(x = v, body)")?;
            let body = self.parse_expr(Mode::Term, depth + 1)?;
            self.expect(Tok::RParen, "usage: have(x: T, proof, body) or have(x = v, body)")?;
            Ok(head_list(
                "have",
                vec![binder_block(name, ty), proof, body],
            ))
        } else if matches!(self.peek(), Some(Tok::Eq)) {
            self.next()?;
            let val = self.parse_expr(Mode::Term, depth + 1)?;
            self.expect(Tok::Comma, "usage: have(x: T, proof, body) or have(x = v, body)")?;
            let body = self.parse_expr(Mode::Term, depth + 1)?;
            self.expect(Tok::RParen, "usage: have(x: T, proof, body) or have(x = v, body)")?;
            Ok(head_list(
                "have",
                vec![
                    RawTerm::List(vec![atom(&name), atom(":="), val]),
                    body,
                ],
            ))
        } else {
            self.pos = checkpoint;
            Err("usage: have(x: T, proof, body) or have(x = v, body)".to_string())
        }
    }

    /// `obtain(pair, (w: W, e: E) => body)` with one or more typed binders.
    fn parse_obtain(&mut self, depth: usize) -> Result<RawTerm, String> {
        self.expect(Tok::LParen, "expected `(` after `obtain`")?;
        let pair = self.parse_expr(Mode::Term, depth + 1)?;
        self.expect(Tok::Comma, "usage: obtain(pair, (w: W, e: E) => body)")?;
        let binders = self.parse_binders(depth, "obtain")?;
        if binders.is_empty() {
            return Err("usage: obtain(pair, (w: W, e: E) => body)".to_string());
        }
        let mut items = vec![atom("obtain")];
        for (name, ann) in &binders {
            let ty = ann.as_ref().ok_or_else(|| "obtain binders need types `(w: W, e: E) => body`".to_string())?;
            items.push(binder_block(name.clone(), ty.clone()));
        }
        let body = self.parse_expr(Mode::Term, depth + 1)?;
        self.expect(Tok::RParen, "usage: obtain(pair, (w: W, e: E) => body)")?;
        items.push(pair);
        items.push(body);
        Ok(RawTerm::List(items))
    }

    /// `Sigma((x: A) => B)` and friends: exactly one annotated binder.
    /// Anything else falls back to a plain call so the shared elaborator
    /// reports the legacy usage error.
    fn parse_binder_call(&mut self, head: &str, depth: usize) -> Result<RawTerm, String> {
        self.expect(Tok::LParen, &format!("expected `(` after `{head}`"))?;
        if self.peek_is_arrow() {
            let binders = self.parse_binders(depth, head)?;
            if binders.len() != 1 {
                return Err(format!("{head} takes a single-binder arrow"));
            }
            let (name, ann) = binders.into_iter().next().unwrap();
            let ty = ann.ok_or_else(|| format!("{head} binder needs a type"))?;
            // The body is a type (the legacy binder+body pair), so nested
            // arrows read as `pi`, matching the old elaborator.
            let body = self.parse_expr(Mode::Type, depth + 1)?;
            self.expect(Tok::RParen, &format!("expected `)` after `{head}`"))?;
            return Ok(RawTerm::List(vec![atom(head), binder_block(name, ty), body]));
        }
        let mut items = vec![atom(head)];
        loop {
            match self.peek() {
                None => return Err("unclosed `(`".to_string()),
                Some(Tok::RParen) => {
                    self.next()?;
                    break;
                }
                _ => {
                    items.push(self.parse_expr(Mode::Term, depth + 1)?);
                    if matches!(self.peek(), Some(Tok::Comma)) {
                        self.next()?;
                    }
                }
            }
        }
        Ok(RawTerm::List(items))
    }

    /// `pi((x: A) => B)` / `lam((x: A) => e)`: force either arrow reading.
    fn parse_escape(&mut self, head: &str, depth: usize) -> Result<RawTerm, String> {
        self.expect(Tok::LParen, &format!("expected `(` after `{head}`"))?;
        if self.peek_is_arrow() {
            let binders = self.parse_binders(depth, head)?;
            let body_mode = if head == "pi" { Mode::Type } else { Mode::Term };
            let body = self.parse_expr(body_mode, depth + 1)?;
            self.expect(Tok::RParen, &format!("expected `)` after `{head}`"))?;
            let mut term = body;
            for (name, ann) in binders.into_iter().rev() {
                let ty = ann.ok_or_else(|| format!("{head} binders need types"))?;
                term = RawTerm::List(vec![atom(head), binder_block(name, ty), term]);
            }
            return Ok(term);
        }
        let mut items = vec![atom(head)];
        loop {
            match self.peek() {
                None => return Err("unclosed `(`".to_string()),
                Some(Tok::RParen) => {
                    self.next()?;
                    break;
                }
                _ => {
                    items.push(self.parse_expr(Mode::Term, depth + 1)?);
                    if matches!(self.peek(), Some(Tok::Comma)) {
                        self.next()?;
                    }
                }
            }
        }
        Ok(RawTerm::List(items))
    }

    /// `change(goal, proof)`: the goal parses in a type slot.
    fn parse_change(&mut self, depth: usize) -> Result<RawTerm, String> {
        self.expect(Tok::LParen, "expected `(` after `change`")?;
        let goal = self.parse_expr(Mode::Type, depth + 1)?;
        self.expect(Tok::Comma, "usage: change(goal, proof)")?;
        let proof = self.parse_expr(Mode::Term, depth + 1)?;
        self.expect(Tok::RParen, "usage: change(goal, proof)")?;
        Ok(head_list("change", vec![goal, proof]))
    }

    /// `induction` in all its shapes: universal, local positional, and the
    /// named-cases object sugar (which splices positionally, with an
    /// optional `generalize`).
    fn parse_induction(&mut self, depth: usize) -> Result<RawTerm, String> {
        self.expect(Tok::LParen, "expected `(` after `induction`")?;
        enum Arg {
            Obj(Vec<(String, RawTerm)>),
            Tm(RawTerm),
        }
        let mut args = Vec::new();
        loop {
            match self.peek() {
                None => return Err("unclosed `(`".to_string()),
                Some(Tok::RParen) => {
                    self.next()?;
                    break;
                }
                Some(Tok::LBrace) => {
                    args.push(Arg::Obj(self.parse_object(depth + 1)?));
                    if matches!(self.peek(), Some(Tok::Comma)) {
                        self.next()?;
                    }
                }
                _ => {
                    args.push(Arg::Tm(self.parse_expr(Mode::Term, depth + 1)?));
                    if matches!(self.peek(), Some(Tok::Comma)) {
                        self.next()?;
                    }
                }
            }
        }
        let usage = "usage: induction(base, step), induction(n, base, step), or induction(n, { zero: ..., succ: ... })";
        let named = |target: RawTerm, fields: Vec<(String, RawTerm)>, gen: Option<RawTerm>| {
            let get = |key: &str| {
                fields
                    .iter()
                    .find(|(k, _)| k == key)
                    .map(|(_, v)| v.clone())
                    .ok_or_else(|| format!("induction cases need `{key}`"))
            };
            if fields.len() != 2 {
                return Err("induction cases need exactly `{ zero: ..., succ: ... }`".to_string());
            }
            let base = get("zero")?;
            let step = get("succ")?;
            let mut items = vec![atom("induction"), target];
            if let Some(g) = gen {
                items.push(g);
            }
            items.push(base);
            items.push(step);
            Ok(RawTerm::List(items))
        };
        match args.len() {
            2 => match (args.remove(0), args.remove(0)) {
                (Arg::Tm(a), Arg::Tm(b)) => Ok(head_list("induction", vec![a, b])),
                (Arg::Tm(t), Arg::Obj(o)) => named(t, o, None),
                _ => Err(usage.to_string()),
            },
            3 => match (args.remove(0), args.remove(0), args.remove(0)) {
                (Arg::Tm(a), Arg::Tm(b), Arg::Tm(c)) => Ok(head_list("induction", vec![a, b, c])),
                (Arg::Tm(t), Arg::Tm(g), Arg::Obj(o)) => named(t, o, Some(g)),
                _ => Err(usage.to_string()),
            },
            4 => {
                let mut items = vec![atom("induction")];
                for arg in args {
                    match arg {
                        Arg::Tm(t) => items.push(t),
                        Arg::Obj(_) => return Err(usage.to_string()),
                    }
                }
                Ok(RawTerm::List(items))
            }
            _ => Err(usage.to_string()),
        }
    }

    /// `cases` in all its shapes, mirroring `parse_induction`: universal
    /// forms and fact forms pass through positionally (the shared
    /// elaborator dispatches on the goal/fact type), while `{...}` objects
    /// splice to the matching positional shape.
    fn parse_cases(&mut self, head: &str, depth: usize) -> Result<RawTerm, String> {
        self.expect(Tok::LParen, &format!("expected `(` after `{head}`"))?;
        enum Arg {
            Obj(Vec<(String, RawTerm)>),
            Tm(RawTerm),
        }
        let mut args = Vec::new();
        loop {
            match self.peek() {
                None => return Err("unclosed `(`".to_string()),
                Some(Tok::RParen) => {
                    self.next()?;
                    break;
                }
                Some(Tok::LBrace) => {
                    args.push(Arg::Obj(self.parse_object(depth + 1)?));
                    if matches!(self.peek(), Some(Tok::Comma)) {
                        self.next()?;
                    }
                }
                _ => {
                    args.push(Arg::Tm(self.parse_expr(Mode::Term, depth + 1)?));
                    if matches!(self.peek(), Some(Tok::Comma)) {
                        self.next()?;
                    }
                }
            }
        }
        let usage = "usage: cases(zero, succ), cases(fact, ...) or cases(v, { ... })";
        // Object sugar only for `cases` (casesEq keeps its positional shape).
        if head == "cases" {
            let named = |target: RawTerm, fields: Vec<(String, RawTerm)>, gen: Option<RawTerm>| {
                let get = |key: &str| {
                    fields
                        .iter()
                        .find(|(k, _)| k == key)
                        .map(|(_, v)| v.clone())
                };
                let mut items = vec![atom("cases"), target];
                if let Some(g) = gen {
                    items.push(g);
                }
                if fields.len() == 2 && get("inl").is_some() && get("inr").is_some() {
                    items.push(get("inl").unwrap());
                    items.push(get("inr").unwrap());
                    return Ok(RawTerm::List(items));
                }
                if fields.len() == 2 && get("zero").is_some() && get("succ").is_some() {
                    items.push(get("zero").unwrap());
                    items.push(get("succ").unwrap());
                    return Ok(RawTerm::List(items));
                }
                if fields.len() == 1 && get("star").is_some() {
                    items.push(get("star").unwrap());
                    return Ok(RawTerm::List(items));
                }
                Err("cases objects need `{ inl:, inr: }`, `{ zero:, succ: }`, or `{ star: }`".to_string())
            };
            if args.len() == 2 && matches!(args[1], Arg::Obj(_)) {
                let first = match args.remove(0) {
                    Arg::Tm(t) => t,
                    Arg::Obj(_) => return Err(usage.to_string()),
                };
                let fields = match args.remove(0) {
                    Arg::Obj(o) => o,
                    Arg::Tm(_) => return Err(usage.to_string()),
                };
                return named(first, fields, None);
            }
            if args.len() == 3 && matches!(args[2], Arg::Obj(_)) {
                let first = match args.remove(0) {
                    Arg::Tm(t) => t,
                    Arg::Obj(_) => return Err(usage.to_string()),
                };
                let gen = match args.remove(0) {
                    Arg::Tm(t) => t,
                    Arg::Obj(_) => return Err(usage.to_string()),
                };
                let fields = match args.remove(0) {
                    Arg::Obj(o) => o,
                    Arg::Tm(_) => return Err(usage.to_string()),
                };
                return named(first, fields, Some(gen));
            }
            let mut items = vec![atom("cases")];
            for arg in args {
                match arg {
                    Arg::Tm(t) => items.push(t),
                    Arg::Obj(_) => return Err(usage.to_string()),
                }
            }
            return Ok(RawTerm::List(items));
        }
        let mut items = vec![atom(head)];
        for arg in args {
            match arg {
                Arg::Tm(t) => items.push(t),
                Arg::Obj(_) => return Err(usage.to_string()),
            }
        }
        Ok(RawTerm::List(items))
    }

    fn parse_decl(&mut self) -> Result<RawDecl, String> {
        let kw = match self.next()? {
            Tok::Ident(k) => k,
            _ => return Err("expected a declaration keyword (`axiom`, `theorem`, `def`, `check`)".to_string()),
        };
        match kw.as_str() {
            "axiom" => {
                let name = self.parse_name()?;
                self.expect(Tok::Colon, "expected `:` after the axiom name")?;
                let ty = self.parse_expr(Mode::Type, 0)?;
                self.expect(Tok::Semi, "expected `;` after the axiom type")?;
                Ok(RawDecl::Axiom { name, ty })
            }
            "theorem" | "def" => {
                let name = self.parse_name()?;
                self.expect(Tok::Colon, "expected `:` after the declaration name")?;
                let ty = self.parse_expr(Mode::Type, 0)?;
                self.expect(Tok::Eq, "expected `=` after the declaration type")?;
                let body = self.parse_expr(Mode::Term, 0)?;
                self.expect(Tok::Semi, "expected `;` after the declaration body")?;
                Ok(RawDecl::Def { name, ty, body })
            }
            "check" => {
                self.expect(Tok::LParen, "expected `(` after `check`")?;
                let term = self.parse_expr(Mode::Term, 0)?;
                self.expect(Tok::RParen, "expected `)` after the checked term")?;
                self.expect(Tok::Colon, "expected `:` after the checked term")?;
                let ty = self.parse_expr(Mode::Type, 0)?;
                self.expect(Tok::Semi, "expected `;` after the checked type")?;
                Ok(RawDecl::Check { term, ty })
            }
            _ => Err(format!("unknown declaration keyword `{kw}`")),
        }
    }
}

/// Parse a whole TypeScript-syntax source file.
pub fn parse_file(src: &str) -> Result<Vec<RawDecl>, String> {
    let mut p = Parser {
        toks: lex(src)?,
        pos: 0,
    };
    let mut decls = Vec::new();
    while p.peek().is_some() {
        decls.push(p.parse_decl()?);
    }
    Ok(decls)
}

/// Inverse of [`renamed`]: legacy list head to TypeScript call head.
fn unrenamed(head: &str) -> &str {
    match head {
        "strong_induction" => "strongInduction",
        "by_cases" => "byCases",
        "by_contra" => "byContra",
        "rewrite-rhs" => "rewriteRhs",
        "rw-rhs" => "rwRhs",
        "rw-in" => "rwIn",
        "simp-in" => "simpIn",
        "simp_all" => "simpAll",
        "norm_num" => "normNum",
        _ => head,
    }
}

/// Render a legacy [`RawTerm`] in the TypeScript syntax, for round-trip
/// testing: `parse_file(render(parse_file(src)))` must elaborate exactly
/// like `src`. `mode` tracks the slot, mirroring the parser.
pub fn render_term(raw: &RawTerm, in_type: bool) -> String {
    match raw {
        RawTerm::Atom(name) => name.clone(),
        RawTerm::List(items) => {
            if items.is_empty() {
                return "()".to_string();
            }
            // Arrow shapes render compactly; anything else is a call.
            if let RawTerm::Atom(head) = &items[0] {
                if (head == "pi" || head == "lam") && items.len() == 3 {
                    if let RawTerm::List(binder) = &items[1] {
                        if binder.len() == 3
                            && matches!(&binder[0], RawTerm::Atom(_))
                            && matches!(&binder[1], RawTerm::Atom(c) if c == ":")
                        {
                            let name = match &binder[0] {
                                RawTerm::Atom(n) => n.clone(),
                                _ => String::new(),
                            };
                            let ann = render_term(&binder[2], true);
                            let arrow = format!("({name}: {ann})");
                            if head == "pi" {
                                let body = render_term(&items[2], true);
                                if in_type {
                                    return format!("{arrow} => {body}");
                                }
                                return format!("pi({arrow} => {body})");
                            } else {
                                let body = render_term(&items[2], false);
                                if !in_type {
                                    return format!("{arrow} => {body}");
                                }
                                return format!("lam({arrow} => {body})");
                            }
                        }
                    }
                }
                if head == "let" && items.len() == 3 {
                    if let RawTerm::List(block) = &items[1] {
                        if block.len() == 5
                            && matches!(&block[0], RawTerm::Atom(_))
                            && matches!(&block[1], RawTerm::Atom(c) if c == ":")
                            && matches!(&block[3], RawTerm::Atom(c) if c == ":=")
                        {
                            let name = match &block[0] {
                                RawTerm::Atom(n) => n.clone(),
                                _ => String::new(),
                            };
                            let ty = render_term(&block[2], true);
                            let val = render_term(&block[4], false);
                            let body = render_term(&items[2], in_type);
                            return format!("let {name}: {ty} = {val}; {body}");
                        }
                    }
                }
                if (head == "Sigma" || head == "Prop.Forall" || head == "Prop.Exists")
                    && items.len() == 3
                {
                    if let RawTerm::List(binder) = &items[1] {
                        if binder.len() == 3
                            && matches!(&binder[0], RawTerm::Atom(_))
                            && matches!(&binder[1], RawTerm::Atom(c) if c == ":")
                        {
                            let name = match &binder[0] {
                                RawTerm::Atom(n) => n.clone(),
                                _ => String::new(),
                            };
                            let ann = render_term(&binder[2], true);
                            let body = render_term(&items[2], true);
                            return format!("{head}(({name}: {ann}) => {body})");
                        }
                    }
                }
                if head == "have" {
                    if items.len() == 4 {
                        if let RawTerm::List(block) = &items[1] {
                            if block.len() == 3
                                && matches!(&block[0], RawTerm::Atom(_))
                                && matches!(&block[1], RawTerm::Atom(c) if c == ":")
                            {
                                let name = match &block[0] {
                                    RawTerm::Atom(n) => n.clone(),
                                    _ => String::new(),
                                };
                                let ty = render_term(&block[2], true);
                                let proof = render_term(&items[2], false);
                                let body = render_term(&items[3], false);
                                return format!("have({name}: {ty}, {proof}, {body})");
                            }
                        }
                    }
                    if items.len() == 3 {
                        if let RawTerm::List(block) = &items[1] {
                            if block.len() == 3
                                && matches!(&block[0], RawTerm::Atom(_))
                                && matches!(&block[1], RawTerm::Atom(c) if c == ":=")
                            {
                                let name = match &block[0] {
                                    RawTerm::Atom(n) => n.clone(),
                                    _ => String::new(),
                                };
                                let val = render_term(&block[2], false);
                                let body = render_term(&items[2], false);
                                return format!("have({name} = {val}, {body})");
                            }
                        }
                    }
                }
                if head == "obtain" && items.len() >= 5 {
                    let mut binders = Vec::new();
                    let mut ok = true;
                    for block in &items[1..items.len() - 2] {
                        match block {
                            RawTerm::List(parts)
                                if parts.len() == 3
                                    && matches!(&parts[0], RawTerm::Atom(_))
                                    && matches!(&parts[1], RawTerm::Atom(c) if c == ":") =>
                            {
                                let name = match &parts[0] {
                                    RawTerm::Atom(n) => n.clone(),
                                    _ => String::new(),
                                };
                                binders.push(format!("{name}: {}", render_term(&parts[2], true)));
                            }
                            _ => {
                                ok = false;
                                break;
                            }
                        }
                    }
                    if ok {
                        let pair = render_term(&items[items.len() - 2], false);
                        let body = render_term(&items[items.len() - 1], false);
                        return format!("obtain({pair}, ({}) => {body})", binders.join(", "));
                    }
                }
                if head == "intro" && (items.len() == 2 || items.len() == 3) {
                    let rest: Vec<String> =
                        items[1..].iter().map(|t| render_term(t, false)).collect();
                    return format!("intro({})", rest.join(", "));
                }
                if head == "induction" && (items.len() == 3 || items.len() == 4 || items.len() == 5) {
                    let rest: Vec<String> =
                        items[1..].iter().map(|t| render_term(t, false)).collect();
                    return format!("induction({})", rest.join(", "));
                }
                if head == "change" && items.len() == 3 {
                    return format!(
                        "change({}, {})",
                        render_term(&items[1], true),
                        render_term(&items[2], false)
                    );
                }
                let callee = unrenamed(head);
                let args: Vec<String> =
                    items[1..].iter().map(|t| render_term(t, false)).collect();
                return format!("{callee}({})", args.join(", "));
            }
            // Head-position application: `(H, args...)`.
            let parts: Vec<String> = items.iter().map(|t| render_term(t, false)).collect();
            format!("({})", parts.join(", "))
        }
    }
}

/// Render one legacy declaration in the TypeScript syntax.
pub fn render_decl(decl: &RawDecl) -> String {
    match decl {
        RawDecl::Axiom { name, ty } => format!("axiom {name}: {};", render_term(ty, true)),
        RawDecl::Def { name, ty, body } => format!(
            "def {name}: {} = {};",
            render_term(ty, true),
            render_term(body, false)
        ),
        RawDecl::Check { term, ty } => format!(
            "check({}): {};",
            render_term(term, false),
            render_term(ty, true)
        ),
    }
}

/// Render a whole legacy file in the TypeScript syntax.
pub fn render_file(decls: &[RawDecl]) -> String {
    decls
        .iter()
        .map(render_decl)
        .collect::<Vec<_>>()
        .join("\n")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syntax::elaborate_source;

    fn elab(src: &str) -> Result<(String, Vec<String>), String> {
        // Debug rendering of the whole environment pins elaboration
        // equivalence, including binder names and generated motives.
        crate::syntax::elaborate_source(src)
            .map(|(env, log)| (format!("{env:?}"), log))
            .map_err(|e| e)
    }

    #[test]
    fn basic_decls_arrows_calls_let() {
        let src = r#"
            // Basic declarations, arrows, calls, and let.
            def one: Nat = succ(zero);
            theorem two: Nat = succ(succ(zero));
            def idNat: (n: Nat) => Nat = (n: Nat) => n;
            def k: (p: Prop) => (q: Prop) => Prop = (p: Prop) => (q: Prop) => p;
            def two2: Nat = let t: Nat = succ(zero); succ(t);
            axiom em: (p: Prop) => Prop.Or(p, Prop.Not(p));
            check(refl(Nat, succ(zero))): Eq(Nat, succ(zero), succ(zero));
            check((n: Nat) => n): (n: Nat) => Nat;
            check(Sigma((x: Nat) => Nat)): Type(0);
            check(Prop.Forall((x: Nat) => Eq(Nat, x, x))): Prop;
        "#;
        let (_, log) = elab(src).expect("basic TS source should elaborate");
        assert_eq!(log.len(), 10);
    }

    #[test]
    fn equivalent_spellings_agree_on_core() {
        let a = "def two: Nat = succ(succ(zero)); check(refl(Nat, succ(zero))): Eq(Nat, succ(zero), succ(zero));";
        let b = "theorem two: Nat = succ(succ(zero)); check(refl(Nat, succ(succ(zero)))): Eq(Nat, succ(succ(zero)), succ(succ(zero)));";
        assert_eq!(elab(a).unwrap(), elab(b).unwrap());
    }

    #[test]
    fn induction_object_matches_positional_induction() {
        // The flagship: `(n: Nat) => induction(n, {...})` must elaborate
        // exactly like the positional universal `induction(base, step)`.
        let ts = r#"
            def zeroIsZero: Eq(Nat, zero, zero) = refl(Nat, zero);
            theorem reflAll: (n: Nat) => Eq(Nat, n, n)
              = (n: Nat) => induction(n, {
                  zero: refl(Nat, zero),
                  succ: (k, ih) => refl(Nat, succ(k))
                });
        "#;
        let positional = r#"
            def zeroIsZero: Eq(Nat, zero, zero) = refl(Nat, zero);
            theorem reflAll: (n: Nat) => Eq(Nat, n, n)
              = induction(refl(Nat, zero), intro(k, intro(ih, refl(Nat, succ(k)))));
        "#;
        assert_eq!(elab(ts).unwrap(), elab(positional).unwrap());
    }

    #[test]
    fn induction_object_with_typed_binders() {
        let ts = r#"
            def congrTest: (n: Nat) => Eq(Nat, n, n)
              = (n: Nat) => induction(n, {
                  zero: refl(Nat, zero),
                  succ: (k: Nat, ih: Eq(Nat, k, k)) => refl(Nat, succ(k))
                });
        "#;
        elab(ts).expect("typed succ binders should elaborate");
    }

    #[test]
    fn have_obtain_intro_shapes() {
        // Bare binders elaborate through `intro`, so goal-directed tactics
        // keep working; typed binders are plain lambdas (opaque to tactics).
        let src = r#"
            def useHave: (p: Prop) => (h: p) => p
              = intro(p, intro(h, have(h2: p, h, h2)));
            check(let x: Nat = zero; x): Nat;
            def useHaveVal: Nat = have(w = succ(zero), succ(w));
            def useObtain: (S: Type(0)) => (s: S) => S
              = (S) => (s) => obtain(pair(Sigma((x: S) => S), s, s), (w: S, e: S) => w);
        "#;
        elab(src).expect("have/intro/let/obtain shapes should elaborate");
    }

    #[test]
    fn renames_and_closers() {
        // A tactic body needs bare binders all the way out: typed arrows
        // are lambdas, which hide the expected type from inner tactics.
        let src = r#"
            def symmTest: (A: Type(0)) => (x: A) => (y: A) => (e: Eq(A, x, y)) => Eq(A, y, x)
              = (A) => (x) => (y) => (e) => symm(e);
            def transTest: (A: Type(0)) => (x: A) => (y: A) => (z: A)
                => (xy: Eq(A, x, y)) => (yz: Eq(A, y, z)) => Eq(A, x, z)
              = (A) => (x) => (y) => (z) => (xy) => (yz) => trans(y, xy, yz);
            check(normNum()): Eq(Nat, zero, zero);
            check(auto): Eq(Nat, zero, zero);
        "#;
        elab(src).expect("renames/closers should elaborate");
    }

    #[test]
    fn rejects_mixed_binders_and_bad_objects() {
        assert!(elab("def x: Nat = (a: Nat, b) => a;").is_err());
        assert!(elab("def x: Nat = (n) => n;").is_err());
        assert!(elab("def x: Nat = induction(zero, { foo: zero });").is_err());
        assert!(elab("def x: Nat = zero").is_err());
    }

    /// Every `.mk` file in the repository must be a render fixpoint with a
    /// consistent elaboration: parse, render canonically, reparse, and get
    /// identical declarations and an identical environment (or a matching
    /// rejection). This pins the grammar and renderer against the whole
    /// corpus: every core form and every tactic the generators and
    /// hand-written proofs use.
    ///
    /// The corpus contains deep-but-legal terms, so like the CLI this runs
    /// on a large-stack thread rather than the small test-driver stack.
    #[test]
    fn corpus_round_trip_parity() {
        std::thread::Builder::new()
            .name("ts-parity".to_string())
            .stack_size(256 * 1024 * 1024)
            .spawn(corpus_round_trip_parity_inner)
            .expect("cannot start parity thread")
            .join()
            .expect("parity thread failed");
    }

    fn corpus_round_trip_parity_inner() {
        let root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"));
        let mut files = Vec::new();
        fn walk(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
            let entries = match std::fs::read_dir(dir) {
                Ok(e) => e,
                Err(_) => return,
            };
            let mut entries: Vec<_> = entries.filter_map(|e| e.ok()).collect();
            entries.sort_by_key(|e| e.path());
            for entry in entries {
                let path = entry.path();
                if path.is_dir() {
                    walk(&path, out);
                } else if path.extension().is_some_and(|e| e == "mk") {
                    out.push(path);
                }
            }
        }
        for dir in ["examples", "arithmetic", "finite", "tests"] {
            walk(&root.join(dir), &mut files);
        }
        assert!(!files.is_empty(), "corpus walk found no .mk files");
        let mut checked = 0usize;
        for path in &files {
            let src = std::fs::read_to_string(path)
                .unwrap_or_else(|e| panic!("cannot read {}: {e}", path.display()));
            let decls = parse_file(&src)
                .unwrap_or_else(|e| panic!("parse failed for {}: {e}", path.display()));
            let rendered = render_file(&decls);
            let redecls = parse_file(&rendered)
                .unwrap_or_else(|e| panic!("reparse failed for {}: {e}", path.display()));
            assert_eq!(
                format!("{decls:?}"),
                format!("{redecls:?}"),
                "fixpoint mismatch for {}",
                path.display()
            );
            let first = elaborate_source(&src).map(|(env, log)| (format!("{env:?}"), log));
            let second =
                elaborate_source(&rendered).map(|(env, log)| (format!("{env:?}"), log));
            match (first, second) {
                (Ok(a), Ok(b)) => assert_eq!(a, b, "env mismatch for {}", path.display()),
                (Err(a), Err(b)) => assert_eq!(a, b, "error mismatch for {}", path.display()),
                (a, b) => panic!(
                    "ok/err divergence for {}: file={} rendered={}",
                    path.display(),
                    if a.is_ok() { "ok" } else { "err" },
                    if b.is_ok() { "ok" } else { "err" },
                ),
            }
            checked += 1;
        }
        assert!(checked >= 60, "expected most of the corpus, saw {checked}");
    }
}
