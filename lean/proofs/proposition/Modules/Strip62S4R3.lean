import Panels
namespace Micic
theorem ok62S4r3 : panelOK 9969 9969 9969 1230 16573144 6000000 (oddMask 22) [] = true := by decide +kernel
theorem cover62S4r3 (k : ℕ) (p : 364435456 < k) (q : k ≤ 388435456) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 16384 := by
  let t := (k-298142883)/4
  have eq : k = 4*t + 9969^2 + 9969^2 + 9969^2 := by
    change k = 4*t + 99380961 + 99380961 + 99380961
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 9969^2 + 9969^2 + 9969^2) 16384 := by
    simp
  refine panelSound (n:=1230) (u:=9968) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok62S4r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
