import Panels
namespace Micic
theorem ok60S3r2 : panelOK 7653 7653 7652 1201 12874832 4020096 0 [] = true := by decide +kernel
theorem cover60S3r2 (k : ℕ) (p : 227189248 < k) (q : k ≤ 243269632) (r : k%4 = 2)  : covered k 12288 := by
  let t := (k-175689922)/4
  have eq : k = 4*t + 7653^2 + 7653^2 + 7652^2 := by
    change k = 4*t + 58568409 + 58568409 + 58553104
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 7653^2 + 7653^2 + 7652^2) 12288 := by
    simp
  refine panelSound (n:=1201) (u:=7652) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok60S3r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
