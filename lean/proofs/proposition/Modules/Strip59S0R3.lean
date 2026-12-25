import Panels
namespace Micic
theorem ok59S0r3 : panelOK 5689 5689 5689 1277 9805180 4718592 (oddMask 22) [] = true := by decide +kernel
theorem cover59S0r3 (k : ℕ) (p : 136314880 < k) (q : k ≤ 155189248) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 9216 := by
  let t := (k-97094163)/4
  have eq : k = 4*t + 5689^2 + 5689^2 + 5689^2 := by
    change k = 4*t + 32364721 + 32364721 + 32364721
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 5689^2 + 5689^2 + 5689^2) 9216 := by
    simp
  refine panelSound (n:=1277) (u:=5688) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok59S0r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
