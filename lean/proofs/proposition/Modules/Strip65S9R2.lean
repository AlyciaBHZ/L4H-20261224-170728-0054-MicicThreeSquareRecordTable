import Panels
namespace Micic
theorem ok65S9r2 : panelOK 15649 15649 15648 1170 25528672 6000000 0 [] = true := by decide +kernel
theorem cover65S9r2 (k : ℕ) (p : 836756992 < k) (q : k ≤ 860756992) (r : k%4 = 2)  : covered k 24576 := by
  let t := (k-734642306)/4
  have eq : k = 4*t + 15649^2 + 15649^2 + 15648^2 := by
    change k = 4*t + 244891201 + 244891201 + 244859904
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 15649^2 + 15649^2 + 15648^2) 24576 := by
    simp
  refine panelSound (n:=1170) (u:=15648) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok65S9r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
