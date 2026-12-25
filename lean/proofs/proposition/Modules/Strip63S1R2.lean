import Panels
namespace Micic
theorem ok63S1r2 : panelOK 11737 11737 11736 1206 19342072 6000000 0 [] = true := by decide +kernel
theorem cover63S1r2 (k : ℕ) (p : 490616320 < k) (q : k ≤ 514616320) (r : k%4 = 2)  : covered k 17408 := by
  let t := (k-413248034)/4
  have eq : k = 4*t + 11737^2 + 11737^2 + 11736^2 := by
    change k = 4*t + 137757169 + 137757169 + 137733696
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 11737^2 + 11737^2 + 11736^2) 17408 := by
    simp
  refine panelSound (n:=1206) (u:=11736) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok63S1r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
