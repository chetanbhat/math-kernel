// Shared reading checkpoint used by the chapters.
#let checkpoint(body) = block(
  fill: luma(247), inset: 10pt, radius: 4pt, width: 100%, breakable: false,
  [*Pause and check* #parbreak() #body],
)
