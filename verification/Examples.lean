module

public meta import ProofAtlas.LiebOxford.Formula

/- The full grids of #378 have prohibitively many arrays. The last
checks evaluate the very same score and moment quotient on a one-cell
grid with two rows, where the four arrays can also be counted by hand. -/
namespace LiebOxfordExamples
open ProofAtlas.LiebOxford

#guard (level 1).K == 24
#guard (level 1).side == 8388608
#guard (level 1).s == 1/4
#guard (level 1).h == 1/65536
#guard ceilCubeRoot 0 == 0
#guard ceilCubeRoot 27 == 3
#guard ceilCubeRoot 28 == 4

meta def tiny : ProofAtlas.LiebOxford.Grid :=
  ⟨1,1,1,2,1,1,by decide,by decide,by decide,by decide,by decide,by decide⟩
meta def occupied : tiny.Cell := (⟨0,tiny.hside⟩,⟨0,tiny.hside⟩,⟨0,tiny.hside⟩)

#guard tiny.score (fun _ _ => none) == 0
#guard tiny.score (fun i _ => if i.val = 0 then some occupied else none) == 1/20
#guard tiny.score (fun _ _ => some occupied) == 1/10
#guard tiny.exponent == 32
#guard tiny.quotient == (2^33+2)/(20*(2^32+2))

end LiebOxfordExamples
