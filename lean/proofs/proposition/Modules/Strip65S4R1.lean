import Panels
namespace Micic
theorem ok65S4r1 : panelOK 14405 14404 14404 1180 23575634 6000000 0 [] = true := by decide +kernel
theorem cover65S4r1 (k : ℕ) (p : 716756992 < k) (q : k ≤ 740756992) (r : k%4 = 1)  : covered k 24576 := by
  let t := (k-622454457)/4
  have eq : k = 4*t + 14405^2 + 14404^2 + 14404^2 := by
    change k = 4*t + 207504025 + 207475216 + 207475216
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 14405^2 + 14404^2 + 14404^2) 24576 := by
    simp
  refine panelSound (n:=1180) (u:=14404) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok65S4r1) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
