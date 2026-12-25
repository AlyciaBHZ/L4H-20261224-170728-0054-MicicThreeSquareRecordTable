import Panels
namespace Micic
theorem ok60S2r3 : panelOK 7177 7177 7177 1288 12165316 6000000 (oddMask 22) [] = true := by decide +kernel
theorem cover60S2r3 (k : ℕ) (p : 203189248 < k) (q : k ≤ 227189248) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 12288 := by
  let t := (k-154527987)/4
  have eq : k = 4*t + 7177^2 + 7177^2 + 7177^2 := by
    change k = 4*t + 51509329 + 51509329 + 51509329
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 7177^2 + 7177^2 + 7177^2) 12288 := by
    simp
  refine panelSound (n:=1288) (u:=7176) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok60S2r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
