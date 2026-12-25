import Panels
namespace Micic
theorem ok62S6r2 : panelOK 10673 10673 10672 1220 17679504 6000000 0 [] = true := by decide +kernel
theorem cover62S6r2 (k : ℕ) (p : 412435456 < k) (q : k ≤ 436435456) (r : k%4 = 2)  : covered k 16384 := by
  let t := (k-341717442)/4
  have eq : k = 4*t + 10673^2 + 10673^2 + 10672^2 := by
    change k = 4*t + 113912929 + 113912929 + 113891584
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 10673^2 + 10673^2 + 10672^2) 16384 := by
    simp
  refine panelSound (n:=1220) (u:=10672) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok62S6r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
