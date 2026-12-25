import Panels
namespace Micic
theorem ok56r2 : panelOK 3901 3901 3900 715 3792952 1572864 0 [] = true := by decide +kernel
theorem cover56r2 (k : ℕ) (p : 60817408 < k) (q : k ≤ 67108864) (r : k%4 = 2)  : covered k 7168 := by
  let t := (k-45645602)/4
  have eq : k = 4*t + 3901^2 + 3901^2 + 3900^2 := by
    change k = 4*t + 15217801 + 15217801 + 15210000
    unfold t
    omega
  refine panelSound (n:=715) (u:=3900) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq (by simp) ?_
  apply panelGood (ok56r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
