import Panels
namespace Micic
theorem ok65S13r2 : panelOK 16581 16581 16580 1164 27000368 6000000 0 [30824190] = true := by decide +kernel
theorem cover65S13r2 (k : ℕ) (p : 932756992 < k) (q : k ≤ 956756992) (r : k%4 = 2)  : covered k 24576 := by
  let t := (k-824755522)/4
  have eq : k = 4*t + 16581^2 + 16581^2 + 16580^2 := by
    change k = 4*t + 274929561 + 274929561 + 274896400
    unfold t
    omega
  have valid : ∀ j ∈ ([30824190] : List ℕ), covered (4*j + 16581^2 + 16581^2 + 16580^2) 24576 := by
    refine List.forall_mem_cons.mpr ⟨⟨18513,18243,16508,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1164) (u:=16580) (l:=[30824190]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok65S13r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
