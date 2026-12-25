import Panels
namespace Micic
theorem ok55r3 : panelOK 2997 2997 2997 1053 2962822 5505024 (oddMask 23) [] = true := by decide +kernel
theorem cover55r3 (k : ℕ) (p : 38797312 < k) (q : k ≤ 60817408) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 6144 := by
  let t := (k-26946027)/4
  have eq : k = 4*t + 2997^2 + 2997^2 + 2997^2 := by
    change k = 4*t + 8982009 + 8982009 + 8982009
    unfold t
    omega
  refine panelSound (n:=1053) (u:=2996) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq (by simp) ?_
  apply panelGood (ok55r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
