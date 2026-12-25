import Panels
namespace Micic
theorem ok65S11r2 : panelOK 16121 16121 16120 1167 26282328 6000000 0 [] = true := by decide +kernel
theorem cover65S11r2 (k : ℕ) (p : 884756992 < k) (q : k ≤ 908756992) (r : k%4 = 2)  : covered k 24576 := by
  let t := (k-779627682)/4
  have eq : k = 4*t + 16121^2 + 16121^2 + 16120^2 := by
    change k = 4*t + 259886641 + 259886641 + 259854400
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 16121^2 + 16121^2 + 16120^2) 24576 := by
    simp
  refine panelSound (n:=1167) (u:=16120) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok65S11r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
