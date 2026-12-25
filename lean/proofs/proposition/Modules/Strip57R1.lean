import Panels
namespace Micic
theorem ok57r1 : panelOK 4129 4128 4128 1354 3994864 12386304 0 [] = true := by decide +kernel
theorem cover57r1 (k : ℕ) (p : 67108864 < k) (q : k ≤ 116654080) (r : k%4 = 1)  : covered k 8192 := by
  let t := (k-51129409)/4
  have eq : k = 4*t + 4129^2 + 4128^2 + 4128^2 := by
    change k = 4*t + 17048641 + 17040384 + 17040384
    unfold t
    omega
  refine panelSound (n:=1354) (u:=4128) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq (by simp) ?_
  apply panelGood (ok57r1) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
