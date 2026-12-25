import Panels
namespace Micic
theorem ok62S8r2 : panelOK 11337 11337 11336 1093 18718856 1545216 0 [] = true := by decide +kernel
theorem cover62S8r2 (k : ℕ) (p : 460435456 < k) (q : k ≤ 466616320) (r : k%4 = 2)  : covered k 16384 := by
  let t := (k-385560034)/4
  have eq : k = 4*t + 11337^2 + 11337^2 + 11336^2 := by
    change k = 4*t + 128527569 + 128527569 + 128504896
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 11337^2 + 11337^2 + 11336^2) 16384 := by
    simp
  refine panelSound (n:=1093) (u:=11336) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok62S8r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
