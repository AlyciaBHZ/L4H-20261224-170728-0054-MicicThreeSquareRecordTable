import Panels
namespace Micic
theorem ok62S2r1 : panelOK 9221 9220 9220 1241 15347954 6000000 0 [] = true := by decide +kernel
theorem cover62S2r1 (k : ℕ) (p : 316435456 < k) (q : k ≤ 340435456) (r : k%4 = 1)  : covered k 16384 := by
  let t := (k-255043641)/4
  have eq : k = 4*t + 9221^2 + 9220^2 + 9220^2 := by
    change k = 4*t + 85026841 + 85008400 + 85008400
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 9221^2 + 9220^2 + 9220^2) 16384 := by
    simp
  refine panelSound (n:=1241) (u:=9220) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok62S2r1) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
