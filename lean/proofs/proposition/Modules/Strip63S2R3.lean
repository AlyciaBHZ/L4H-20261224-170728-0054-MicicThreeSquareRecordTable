import Panels
namespace Micic
theorem ok63S2r3 : panelOK 12045 12045 12045 1203 19842562 6000000 (oddMask 22) [20060808, 24245908, 25740658] = true := by decide +kernel
theorem cover63S2r3 (k : ℕ) (p : 514616320 < k) (q : k ≤ 538616320) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 17408 := by
  let t := (k-435246075)/4
  have eq : k = 4*t + 12045^2 + 12045^2 + 12045^2 := by
    change k = 4*t + 145082025 + 145082025 + 145082025
    unfold t
    omega
  have valid : ∀ j ∈ ([20060808, 24245908, 25740658] : List ℕ), covered (4*j + 12045^2 + 12045^2 + 12045^2) 17408 := by
    refine List.forall_mem_cons.mpr ⟨⟨13867,13583,11777,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨14103,14093,11607,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨14397,14227,11337,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1203) (u:=12044) (l:=[20060808, 24245908, 25740658]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok63S2r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
