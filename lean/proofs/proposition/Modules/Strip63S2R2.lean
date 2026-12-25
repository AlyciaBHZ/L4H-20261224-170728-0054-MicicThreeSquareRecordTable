import Panels
namespace Micic
theorem ok63S2r2 : panelOK 12045 12045 12044 1203 19848584 6000000 0 [] = true := by decide +kernel
theorem cover63S2r2 (k : ℕ) (p : 514616320 < k) (q : k ≤ 538616320) (r : k%4 = 2)  : covered k 17408 := by
  let t := (k-435221986)/4
  have eq : k = 4*t + 12045^2 + 12045^2 + 12044^2 := by
    change k = 4*t + 145082025 + 145082025 + 145057936
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 12045^2 + 12045^2 + 12044^2) 17408 := by
    simp
  refine panelSound (n:=1203) (u:=12044) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok63S2r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
