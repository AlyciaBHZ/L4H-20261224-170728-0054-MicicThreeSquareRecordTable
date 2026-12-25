import Panels
namespace Micic
theorem ok64S0r2 : panelOK 12429 12429 12428 1199 20461064 6000000 0 [] = true := by decide +kernel
theorem cover64S0r2 (k : ℕ) (p : 545259520 < k) (q : k ≤ 569259520) (r : k%4 = 2)  : covered k 18432 := by
  let t := (k-463415266)/4
  have eq : k = 4*t + 12429^2 + 12429^2 + 12428^2 := by
    change k = 4*t + 154480041 + 154480041 + 154455184
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 12429^2 + 12429^2 + 12428^2) 18432 := by
    simp
  refine panelSound (n:=1199) (u:=12428) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok64S0r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
