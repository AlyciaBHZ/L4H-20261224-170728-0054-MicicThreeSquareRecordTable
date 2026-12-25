import Panels
namespace Micic
theorem ok63S1r3 : panelOK 11737 11737 11737 1206 19336204 6000000 (oddMask 22) [22343440, 22589230] = true := by decide +kernel
theorem cover63S1r3 (k : ℕ) (p : 490616320 < k) (q : k ≤ 514616320) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 17408 := by
  let t := (k-413271507)/4
  have eq : k = 4*t + 11737^2 + 11737^2 + 11737^2 := by
    change k = 4*t + 137757169 + 137757169 + 137757169
    unfold t
    omega
  have valid : ∀ j ∈ ([22343440, 22589230] : List ℕ), covered (4*j + 11737^2 + 11737^2 + 11737^2) 17408 := by
    refine List.forall_mem_cons.mpr ⟨⟨13869,13509,11305,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨13797,13357,11613,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1206) (u:=11736) (l:=[22343440, 22589230]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok63S1r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
