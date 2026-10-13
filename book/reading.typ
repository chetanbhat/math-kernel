// Shared reading helpers used by the chapters.
#let checkpoint(body) = block(
  fill: luma(247), inset: 10pt, radius: 4pt, width: 100%, breakable: false,
  [*Pause and check* #parbreak() #body],
)
// Start-here box: one tiny worked example before any jargon.
#let intuition(body) = block(
  fill: rgb("#eef6ff"), inset: 10pt, radius: 4pt, width: 100%, breakable: false,
  [*Start here — one tiny example* #parbreak() #body],
)
// One-sentence takeaway in plain words.
#let recap(body) = block(
  fill: rgb("#f3fbf0"), inset: 10pt, radius: 4pt, width: 100%, breakable: false,
  [*Remember just this* #parbreak() #body],
)
