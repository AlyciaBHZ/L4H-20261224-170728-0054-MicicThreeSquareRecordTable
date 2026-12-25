import Panels
namespace Micic
theorem ok56r3 : panelOK 3901 3901 3901 715 3791002 1572864 (oddMask 23) [] = true := by decide +kernel
theorem cover56r3 (k : ℕ) (p : 60817408 < k) (q : k ≤ 67108864) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 7168 := by
  let t := (k-45653403)/4
  have eq : k = 4*t + 3901^2 + 3901^2 + 3901^2 := by
    change k = 4*t + 15217801 + 15217801 + 15217801
    unfold t
    omega
  refine panelSound (n:=715) (u:=3900) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq (by simp) ?_
  apply panelGood (ok56r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
