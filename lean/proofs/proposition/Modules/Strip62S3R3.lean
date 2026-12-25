import Panels
namespace Micic
theorem ok62S3r3 : panelOK 9601 9601 9601 1236 15974464 6000000 (oddMask 22) [] = true := by decide +kernel
theorem cover62S3r3 (k : ℕ) (p : 340435456 < k) (q : k ≤ 364435456) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 16384 := by
  let t := (k-276537603)/4
  have eq : k = 4*t + 9601^2 + 9601^2 + 9601^2 := by
    change k = 4*t + 92179201 + 92179201 + 92179201
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 9601^2 + 9601^2 + 9601^2) 16384 := by
    simp
  refine panelSound (n:=1236) (u:=9600) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok62S3r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
