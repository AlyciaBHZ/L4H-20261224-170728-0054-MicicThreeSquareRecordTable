import Panels
namespace Micic
theorem ok59S0r2 : panelOK 5689 5689 5688 1277 9808024 4718592 0 [] = true := by decide +kernel
theorem cover59S0r2 (k : ℕ) (p : 136314880 < k) (q : k ≤ 155189248) (r : k%4 = 2)  : covered k 9216 := by
  let t := (k-97082786)/4
  have eq : k = 4*t + 5689^2 + 5689^2 + 5688^2 := by
    change k = 4*t + 32364721 + 32364721 + 32353344
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 5689^2 + 5689^2 + 5688^2) 9216 := by
    simp
  refine panelSound (n:=1277) (u:=5688) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok59S0r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
