// Shared reading helpers used by the chapters.
#let checkpoint(body) = block(
  fill: luma(247), inset: 10pt, radius: 4pt, width: 100%, breakable: false,
  [*Checkpoint* #parbreak() #body],
)
// Intuition box: concrete worked example before general rules.
#let intuition(body) = block(
  fill: rgb("#eef6ff"), inset: 10pt, radius: 4pt, width: 100%, breakable: false,
  [*Intuition* #parbreak() #body],
)
// Core takeaway in clear terms.
#let recap(body) = block(
  fill: rgb("#f3fbf0"), inset: 10pt, radius: 4pt, width: 100%, breakable: false,
  [*Key Takeaway* #parbreak() #body],
)
