import Panels
namespace Micic
theorem ok62S3r1 : panelOK 9601 9600 9600 1236 15984064 6000000 0 [] = true := by decide +kernel
theorem cover62S3r1 (k : ℕ) (p : 340435456 < k) (q : k ≤ 364435456) (r : k%4 = 1)  : covered k 16384 := by
  let t := (k-276499201)/4
  have eq : k = 4*t + 9601^2 + 9600^2 + 9600^2 := by
    change k = 4*t + 92179201 + 92160000 + 92160000
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 9601^2 + 9600^2 + 9600^2) 16384 := by
    simp
  refine panelSound (n:=1236) (u:=9600) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok62S3r1) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
