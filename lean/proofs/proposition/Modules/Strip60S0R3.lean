import Panels
namespace Micic
theorem ok60S0r3 : panelOK 6141 6141 6141 1319 10513402 6000000 (oddMask 22) [] = true := by decide +kernel
theorem cover60S0r3 (k : ℕ) (p : 155189248 < k) (q : k ≤ 179189248) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 12288 := by
  let t := (k-113135643)/4
  have eq : k = 4*t + 6141^2 + 6141^2 + 6141^2 := by
    change k = 4*t + 37711881 + 37711881 + 37711881
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 6141^2 + 6141^2 + 6141^2) 12288 := by
    simp
  refine panelSound (n:=1319) (u:=6140) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok60S0r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
