import Panels
namespace Micic
theorem ok65S1r1 : panelOK 13609 13608 13608 1186 22299196 6000000 0 [] = true := by decide +kernel
theorem cover65S1r1 (k : ℕ) (p : 644756992 < k) (q : k ≤ 668756992) (r : k%4 = 1)  : covered k 24576 := by
  let t := (k-555560209)/4
  have eq : k = 4*t + 13609^2 + 13608^2 + 13608^2 := by
    change k = 4*t + 185204881 + 185177664 + 185177664
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 13609^2 + 13608^2 + 13608^2) 24576 := by
    simp
  refine panelSound (n:=1186) (u:=13608) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok65S1r1) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
