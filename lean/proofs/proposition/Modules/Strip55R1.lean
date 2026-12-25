import Panels
namespace Micic
theorem ok55r1 : panelOK 2997 2996 2996 1053 2965818 5505024 0 [] = true := by decide +kernel
theorem cover55r1 (k : ℕ) (p : 38797312 < k) (q : k ≤ 60817408) (r : k%4 = 1)  : covered k 6144 := by
  let t := (k-26934041)/4
  have eq : k = 4*t + 2997^2 + 2996^2 + 2996^2 := by
    change k = 4*t + 8982009 + 8976016 + 8976016
    unfold t
    omega
  refine panelSound (n:=1053) (u:=2996) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq (by simp) ?_
  apply panelGood (ok55r1) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
