import Panels
namespace Micic
theorem ok61S1r2 : panelOK 8389 8389 8388 1061 14040112 291456 0 [] = true := by decide +kernel
theorem cover61S1r2 (k : ℕ) (p : 267269632 < k) (q : k ≤ 268435456) (r : k%4 = 2)  : covered k 14336 := by
  let t := (k-211109186)/4
  have eq : k = 4*t + 8389^2 + 8389^2 + 8388^2 := by
    change k = 4*t + 70375321 + 70375321 + 70358544
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 8389^2 + 8389^2 + 8388^2) 14336 := by
    simp
  refine panelSound (n:=1061) (u:=8388) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok61S1r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
