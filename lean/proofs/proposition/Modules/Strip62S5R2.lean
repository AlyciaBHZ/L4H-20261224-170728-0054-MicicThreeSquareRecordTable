import Panels
namespace Micic
theorem ok62S5r2 : panelOK 10329 10329 10328 1224 17097848 6000000 0 [] = true := by decide +kernel
theorem cover62S5r2 (k : ℕ) (p : 388435456 < k) (q : k ≤ 412435456) (r : k%4 = 2)  : covered k 16384 := by
  let t := (k-320044066)/4
  have eq : k = 4*t + 10329^2 + 10329^2 + 10328^2 := by
    change k = 4*t + 106688241 + 106688241 + 106667584
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 10329^2 + 10329^2 + 10328^2) 16384 := by
    simp
  refine panelSound (n:=1224) (u:=10328) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok62S5r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
