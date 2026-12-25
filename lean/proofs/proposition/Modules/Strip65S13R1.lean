import Panels
namespace Micic
theorem ok65S13r1 : panelOK 16581 16580 16580 1164 27008658 6000000 0 [27571913, 28277339] = true := by decide +kernel
theorem cover65S13r1 (k : ℕ) (p : 932756992 < k) (q : k ≤ 956756992) (r : k%4 = 1)  : covered k 24576 := by
  let t := (k-824722361)/4
  have eq : k = 4*t + 16581^2 + 16580^2 + 16580^2 := by
    change k = 4*t + 274929561 + 274896400 + 274896400
    unfold t
    omega
  have valid : ∀ j ∈ ([27571913, 28277339] : List ℕ), covered (4*j + 16581^2 + 16580^2 + 16580^2) 24576 := by
    refine List.forall_mem_cons.mpr ⟨⟨18443,18000,16458,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18276,18190,16521,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1164) (u:=16580) (l:=[27571913, 28277339]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok65S13r1) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
