import Panels
namespace Micic
theorem ok63S0r2 : panelOK 11421 11421 11420 1209 18830360 6000000 0 [] = true := by decide +kernel
theorem cover63S0r2 (k : ℕ) (p : 466616320 < k) (q : k ≤ 490616320) (r : k%4 = 2)  : covered k 17408 := by
  let t := (k-391294882)/4
  have eq : k = 4*t + 11421^2 + 11421^2 + 11420^2 := by
    change k = 4*t + 130439241 + 130439241 + 130416400
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 11421^2 + 11421^2 + 11420^2) 17408 := by
    simp
  refine panelSound (n:=1209) (u:=11420) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok63S0r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
