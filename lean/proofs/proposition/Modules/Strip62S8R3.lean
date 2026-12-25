import Panels
namespace Micic
theorem ok62S8r3 : panelOK 11337 11337 11337 1093 18713188 1545216 (oddMask 22) [] = true := by decide +kernel
theorem cover62S8r3 (k : ℕ) (p : 460435456 < k) (q : k ≤ 466616320) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 16384 := by
  let t := (k-385582707)/4
  have eq : k = 4*t + 11337^2 + 11337^2 + 11337^2 := by
    change k = 4*t + 128527569 + 128527569 + 128527569
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 11337^2 + 11337^2 + 11337^2) 16384 := by
    simp
  refine panelSound (n:=1093) (u:=11336) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok62S8r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
