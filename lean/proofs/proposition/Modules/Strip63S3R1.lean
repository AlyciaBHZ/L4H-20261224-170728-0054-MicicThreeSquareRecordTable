import Panels
namespace Micic
theorem ok63S3r1 : panelOK 12349 12348 12348 1092 20293078 1660800 0 [] = true := by decide +kernel
theorem cover63S3r1 (k : ℕ) (p : 538616320 < k) (q : k ≤ 545259520) (r : k%4 = 1)  : covered k 17408 := by
  let t := (k-457444009)/4
  have eq : k = 4*t + 12349^2 + 12348^2 + 12348^2 := by
    change k = 4*t + 152497801 + 152473104 + 152473104
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 12349^2 + 12348^2 + 12348^2) 17408 := by
    simp
  refine panelSound (n:=1092) (u:=12348) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok63S3r1) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
