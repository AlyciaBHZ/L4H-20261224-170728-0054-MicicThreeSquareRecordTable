import Panels
namespace Micic
theorem ok64S2r1 : panelOK 13013 13012 13012 1191 21324266 6000000 0 [] = true := by decide +kernel
theorem cover64S2r1 (k : ℕ) (p : 593259520 < k) (q : k ≤ 617259520) (r : k%4 = 1)  : covered k 18432 := by
  let t := (k-507962457)/4
  have eq : k = 4*t + 13013^2 + 13012^2 + 13012^2 := by
    change k = 4*t + 169338169 + 169312144 + 169312144
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 13013^2 + 13012^2 + 13012^2) 18432 := by
    simp
  refine panelSound (n:=1191) (u:=13012) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok64S2r1) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
