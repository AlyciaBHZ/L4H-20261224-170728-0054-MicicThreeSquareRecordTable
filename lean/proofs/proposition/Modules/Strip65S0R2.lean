import Panels
namespace Micic
theorem ok65S0r2 : panelOK 13333 13333 13332 1189 21869248 6000000 0 [] = true := by decide +kernel
theorem cover65S0r2 (k : ℕ) (p : 620756992 < k) (q : k ≤ 644756992) (r : k%4 = 2)  : covered k 24576 := by
  let t := (k-533280002)/4
  have eq : k = 4*t + 13333^2 + 13333^2 + 13332^2 := by
    change k = 4*t + 177768889 + 177768889 + 177742224
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 13333^2 + 13333^2 + 13332^2) 24576 := by
    simp
  refine panelSound (n:=1189) (u:=13332) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok65S0r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
