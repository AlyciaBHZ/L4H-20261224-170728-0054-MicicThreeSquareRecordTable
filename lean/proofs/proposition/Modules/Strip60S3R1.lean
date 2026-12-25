import Panels
namespace Micic
theorem ok60S3r1 : panelOK 7653 7652 7652 1201 12878658 4020096 0 [] = true := by decide +kernel
theorem cover60S3r1 (k : ℕ) (p : 227189248 < k) (q : k ≤ 243269632) (r : k%4 = 1)  : covered k 12288 := by
  let t := (k-175674617)/4
  have eq : k = 4*t + 7653^2 + 7652^2 + 7652^2 := by
    change k = 4*t + 58568409 + 58553104 + 58553104
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 7653^2 + 7652^2 + 7652^2) 12288 := by
    simp
  refine panelSound (n:=1201) (u:=7652) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok60S3r1) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
