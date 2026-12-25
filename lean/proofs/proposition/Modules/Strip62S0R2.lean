import Panels
namespace Micic
theorem ok62S0r2 : panelOK 8409 8409 8408 1258 14079608 6000000 0 [] = true := by decide +kernel
theorem cover62S0r2 (k : ℕ) (p : 268435456 < k) (q : k ≤ 292435456) (r : k%4 = 2)  : covered k 16384 := by
  let t := (k-212117026)/4
  have eq : k = 4*t + 8409^2 + 8409^2 + 8408^2 := by
    change k = 4*t + 70711281 + 70711281 + 70694464
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 8409^2 + 8409^2 + 8408^2) 16384 := by
    simp
  refine panelSound (n:=1258) (u:=8408) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok62S0r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
