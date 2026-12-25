import Panels
namespace Micic
theorem ok62S4r2 : panelOK 9969 9969 9968 1230 16578128 6000000 0 [] = true := by decide +kernel
theorem cover62S4r2 (k : ℕ) (p : 364435456 < k) (q : k ≤ 388435456) (r : k%4 = 2)  : covered k 16384 := by
  let t := (k-298122946)/4
  have eq : k = 4*t + 9969^2 + 9969^2 + 9968^2 := by
    change k = 4*t + 99380961 + 99380961 + 99361024
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 9969^2 + 9969^2 + 9968^2) 16384 := by
    simp
  refine panelSound (n:=1230) (u:=9968) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok62S4r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
