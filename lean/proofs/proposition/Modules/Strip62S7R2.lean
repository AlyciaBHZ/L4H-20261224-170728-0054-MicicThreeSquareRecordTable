import Panels
namespace Micic
theorem ok62S7r2 : panelOK 11009 11009 11008 1215 18215808 6000000 0 [] = true := by decide +kernel
theorem cover62S7r2 (k : ℕ) (p : 436435456 < k) (q : k ≤ 460435456) (r : k%4 = 2)  : covered k 16384 := by
  let t := (k-363572226)/4
  have eq : k = 4*t + 11009^2 + 11009^2 + 11008^2 := by
    change k = 4*t + 121198081 + 121198081 + 121176064
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 11009^2 + 11009^2 + 11008^2) 16384 := by
    simp
  refine panelSound (n:=1215) (u:=11008) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok62S7r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
