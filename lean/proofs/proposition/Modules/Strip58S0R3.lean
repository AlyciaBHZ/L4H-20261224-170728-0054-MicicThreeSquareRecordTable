import Panels
namespace Micic
theorem ok58S0r3 : panelOK 5185 5185 5185 1303 9000352 4915200 (oddMask 22) [] = true := by decide +kernel
theorem cover58S0r3 (k : ℕ) (p : 116654080 < k) (q : k ≤ 136314880) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 8704 := by
  let t := (k-80652675)/4
  have eq : k = 4*t + 5185^2 + 5185^2 + 5185^2 := by
    change k = 4*t + 26884225 + 26884225 + 26884225
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 5185^2 + 5185^2 + 5185^2) 8704 := by
    simp
  refine panelSound (n:=1303) (u:=5184) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok58S0r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
