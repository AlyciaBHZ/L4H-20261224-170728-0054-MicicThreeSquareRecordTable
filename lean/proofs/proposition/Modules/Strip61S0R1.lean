import Panels
namespace Micic
theorem ok61S0r1 : panelOK 7953 7952 7952 1268 13387704 6000000 0 [] = true := by decide +kernel
theorem cover61S0r1 (k : ℕ) (p : 243269632 < k) (q : k ≤ 267269632) (r : k%4 = 1)  : covered k 14336 := by
  let t := (k-189718817)/4
  have eq : k = 4*t + 7953^2 + 7952^2 + 7952^2 := by
    change k = 4*t + 63250209 + 63234304 + 63234304
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 7953^2 + 7952^2 + 7952^2) 14336 := by
    simp
  refine panelSound (n:=1268) (u:=7952) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok61S0r1) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
