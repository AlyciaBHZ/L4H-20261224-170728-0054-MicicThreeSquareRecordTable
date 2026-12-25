import Panels
namespace Micic
theorem ok65S5r1 : panelOK 14661 14660 14660 1178 23995218 6000000 0 [] = true := by decide +kernel
theorem cover65S5r1 (k : ℕ) (p : 740756992 < k) (q : k ≤ 764756992) (r : k%4 = 1)  : covered k 24576 := by
  let t := (k-644776121)/4
  have eq : k = 4*t + 14661^2 + 14660^2 + 14660^2 := by
    change k = 4*t + 214944921 + 214915600 + 214915600
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 14661^2 + 14660^2 + 14660^2) 24576 := by
    simp
  refine panelSound (n:=1178) (u:=14660) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok65S5r1) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
