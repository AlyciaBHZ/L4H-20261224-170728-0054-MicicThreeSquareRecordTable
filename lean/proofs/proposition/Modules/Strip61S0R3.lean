import Panels
namespace Micic
theorem ok61S0r3 : panelOK 7953 7953 7953 1268 13379752 6000000 (oddMask 22) [] = true := by decide +kernel
theorem cover61S0r3 (k : ℕ) (p : 243269632 < k) (q : k ≤ 267269632) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 14336 := by
  let t := (k-189750627)/4
  have eq : k = 4*t + 7953^2 + 7953^2 + 7953^2 := by
    change k = 4*t + 63250209 + 63250209 + 63250209
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 7953^2 + 7953^2 + 7953^2) 14336 := by
    simp
  refine panelSound (n:=1268) (u:=7952) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok61S0r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
