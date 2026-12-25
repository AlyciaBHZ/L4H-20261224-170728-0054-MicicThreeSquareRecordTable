import Panels
namespace Micic
theorem ok60S1r3 : panelOK 6677 6677 6677 1302 11360566 6000000 (oddMask 22) [] = true := by decide +kernel
theorem cover60S1r3 (k : ℕ) (p : 179189248 < k) (q : k ≤ 203189248) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 12288 := by
  let t := (k-133746987)/4
  have eq : k = 4*t + 6677^2 + 6677^2 + 6677^2 := by
    change k = 4*t + 44582329 + 44582329 + 44582329
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 6677^2 + 6677^2 + 6677^2) 12288 := by
    simp
  refine panelSound (n:=1302) (u:=6676) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok60S1r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
