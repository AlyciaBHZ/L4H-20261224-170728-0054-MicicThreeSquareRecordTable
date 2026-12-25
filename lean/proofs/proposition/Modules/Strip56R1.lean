import Panels
namespace Micic
theorem ok56r1 : panelOK 3901 3900 3900 715 3794902 1572864 0 [] = true := by decide +kernel
theorem cover56r1 (k : ℕ) (p : 60817408 < k) (q : k ≤ 67108864) (r : k%4 = 1)  : covered k 7168 := by
  let t := (k-45637801)/4
  have eq : k = 4*t + 3901^2 + 3900^2 + 3900^2 := by
    change k = 4*t + 15217801 + 15210000 + 15210000
    unfold t
    omega
  refine panelSound (n:=715) (u:=3900) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq (by simp) ?_
  apply panelGood (ok56r1) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
