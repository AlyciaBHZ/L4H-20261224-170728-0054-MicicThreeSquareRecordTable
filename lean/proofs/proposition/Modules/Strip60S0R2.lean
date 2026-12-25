import Panels
namespace Micic
theorem ok60S0r2 : panelOK 6141 6141 6140 1319 10516472 6000000 0 [] = true := by decide +kernel
theorem cover60S0r2 (k : ℕ) (p : 155189248 < k) (q : k ≤ 179189248) (r : k%4 = 2)  : covered k 12288 := by
  let t := (k-113123362)/4
  have eq : k = 4*t + 6141^2 + 6141^2 + 6140^2 := by
    change k = 4*t + 37711881 + 37711881 + 37699600
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 6141^2 + 6141^2 + 6140^2) 12288 := by
    simp
  refine panelSound (n:=1319) (u:=6140) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok60S0r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
