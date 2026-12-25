import Panels
namespace Micic
theorem ok62S0r3 : panelOK 8409 8409 8409 1258 14075404 6000000 (oddMask 22) [] = true := by decide +kernel
theorem cover62S0r3 (k : ℕ) (p : 268435456 < k) (q : k ≤ 292435456) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 16384 := by
  let t := (k-212133843)/4
  have eq : k = 4*t + 8409^2 + 8409^2 + 8409^2 := by
    change k = 4*t + 70711281 + 70711281 + 70711281
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 8409^2 + 8409^2 + 8409^2) 16384 := by
    simp
  refine panelSound (n:=1258) (u:=8408) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok62S0r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
