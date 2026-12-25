import Panels
namespace Micic
theorem ok62S1r3 : panelOK 8821 8821 8821 1250 14751334 6000000 (oddMask 22) [] = true := by decide +kernel
theorem cover62S1r3 (k : ℕ) (p : 292435456 < k) (q : k ≤ 316435456) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 16384 := by
  let t := (k-233430123)/4
  have eq : k = 4*t + 8821^2 + 8821^2 + 8821^2 := by
    change k = 4*t + 77810041 + 77810041 + 77810041
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 8821^2 + 8821^2 + 8821^2) 16384 := by
    simp
  refine panelSound (n:=1250) (u:=8820) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok62S1r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
