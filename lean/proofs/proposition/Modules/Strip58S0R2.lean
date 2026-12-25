import Panels
namespace Micic
theorem ok58S0r2 : panelOK 5185 5185 5184 1303 9002944 4915200 0 [] = true := by decide +kernel
theorem cover58S0r2 (k : ℕ) (p : 116654080 < k) (q : k ≤ 136314880) (r : k%4 = 2)  : covered k 8704 := by
  let t := (k-80642306)/4
  have eq : k = 4*t + 5185^2 + 5185^2 + 5184^2 := by
    change k = 4*t + 26884225 + 26884225 + 26873856
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 5185^2 + 5185^2 + 5184^2) 8704 := by
    simp
  refine panelSound (n:=1303) (u:=5184) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok58S0r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
