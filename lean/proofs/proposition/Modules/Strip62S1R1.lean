import Panels
namespace Micic
theorem ok62S1r1 : panelOK 8821 8820 8820 1250 14760154 6000000 0 [] = true := by decide +kernel
theorem cover62S1r1 (k : ℕ) (p : 292435456 < k) (q : k ≤ 316435456) (r : k%4 = 1)  : covered k 16384 := by
  let t := (k-233394841)/4
  have eq : k = 4*t + 8821^2 + 8820^2 + 8820^2 := by
    change k = 4*t + 77810041 + 77792400 + 77792400
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 8821^2 + 8820^2 + 8820^2) 16384 := by
    simp
  refine panelSound (n:=1250) (u:=8820) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok62S1r1) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
