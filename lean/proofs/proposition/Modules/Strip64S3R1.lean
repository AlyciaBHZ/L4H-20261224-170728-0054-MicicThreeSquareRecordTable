import Panels
namespace Micic
theorem ok64S3r1 : panelOK 13293 13292 13292 1071 21800286 874368 0 [] = true := by decide +kernel
theorem cover64S3r1 (k : ℕ) (p : 617259520 < k) (q : k ≤ 620756992) (r : k%4 = 1)  : covered k 18432 := by
  let t := (k-530058377)/4
  have eq : k = 4*t + 13293^2 + 13292^2 + 13292^2 := by
    change k = 4*t + 176703849 + 176677264 + 176677264
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 13293^2 + 13292^2 + 13292^2) 18432 := by
    simp
  refine panelSound (n:=1071) (u:=13292) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok64S3r1) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
