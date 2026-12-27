import SqPack.T13.Opus.CircKernel

/-! A circulant graph on 359 vertices: the masks of its red and of its blue distances. -/

namespace SqPack.T13.Opus.K614

/-- Bit `d` is set when `d` is a distance of the graph. -/
def red : ℕ :=
  0x7913d4000881ba006e80100058b8762e1d880014c3cf00f3c3280011b8746e1d1a00080176005d8110002bc89e

def blue : ℕ :=
  0x6ec2bfff77e45ff917fefffa74789d1e277ffeb3c30ff0c3cd7ffee478b91e2e5fff7fe89ffa27eefffd43760

end SqPack.T13.Opus.K614
