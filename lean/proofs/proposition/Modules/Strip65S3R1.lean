import Panels
namespace Micic
theorem ok65S3r1 : panelOK 14145 14144 14144 1182 23142624 6000000 0 [] = true := by decide +kernel
theorem cover65S3r1 (k : ℕ) (p : 692756992 < k) (q : k ≤ 716756992) (r : k%4 = 1)  : covered k 24576 := by
  let t := (k-600186497)/4
  have eq : k = 4*t + 14145^2 + 14144^2 + 14144^2 := by
    change k = 4*t + 200081025 + 200052736 + 200052736
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 14145^2 + 14144^2 + 14144^2) 24576 := by
    simp
  refine panelSound (n:=1182) (u:=14144) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok65S3r1) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
