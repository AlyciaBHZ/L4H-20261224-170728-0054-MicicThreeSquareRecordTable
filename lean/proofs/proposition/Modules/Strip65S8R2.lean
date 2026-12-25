import Panels
namespace Micic
theorem ok65S8r2 : panelOK 15409 15409 15408 1171 25118992 6000000 0 [] = true := by decide +kernel
theorem cover65S8r2 (k : ℕ) (p : 812756992 < k) (q : k ≤ 836756992) (r : k%4 = 2)  : covered k 24576 := by
  let t := (k-712281026)/4
  have eq : k = 4*t + 15409^2 + 15409^2 + 15408^2 := by
    change k = 4*t + 237437281 + 237437281 + 237406464
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 15409^2 + 15409^2 + 15408^2) 24576 := by
    simp
  refine panelSound (n:=1171) (u:=15408) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok65S8r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
