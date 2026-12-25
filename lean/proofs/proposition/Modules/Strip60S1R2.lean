import Panels
namespace Micic
theorem ok60S1r2 : panelOK 6677 6677 6676 1302 11363904 6000000 0 [] = true := by decide +kernel
theorem cover60S1r2 (k : ℕ) (p : 179189248 < k) (q : k ≤ 203189248) (r : k%4 = 2)  : covered k 12288 := by
  let t := (k-133733634)/4
  have eq : k = 4*t + 6677^2 + 6677^2 + 6676^2 := by
    change k = 4*t + 44582329 + 44582329 + 44568976
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 6677^2 + 6677^2 + 6676^2) 12288 := by
    simp
  refine panelSound (n:=1302) (u:=6676) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok60S1r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
