import Panels
namespace Micic
theorem ok54r1 : panelOK 2969 2968 2968 514 1911428 1179648 0 [] = true := by decide +kernel
theorem cover54r1 (k : ℕ) (p : 34078720 < k) (q : k ≤ 38797312) (r : k%4 = 1)  : covered k 4608 := by
  let t := (k-26433009)/4
  have eq : k = 4*t + 2969^2 + 2968^2 + 2968^2 := by
    change k = 4*t + 8814961 + 8809024 + 8809024
    unfold t
    omega
  refine panelSound (n:=514) (u:=2968) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq (by simp) ?_
  apply panelGood (ok54r1) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
