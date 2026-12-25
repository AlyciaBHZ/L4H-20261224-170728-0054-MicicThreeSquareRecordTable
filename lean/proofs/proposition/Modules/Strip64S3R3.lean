import Panels
namespace Micic
theorem ok64S3r3 : panelOK 13293 13293 13293 1071 21786994 874368 (oddMask 22) [21811420, 21822460, 21884394, 21963370, 22055044, 22115230, 22177870, 22372800, 22498234, 22610434] = true := by decide +kernel
theorem cover64S3r3 (k : ℕ) (p : 617259520 < k) (q : k ≤ 620756992) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 18432 := by
  let t := (k-530111547)/4
  have eq : k = 4*t + 13293^2 + 13293^2 + 13293^2 := by
    change k = 4*t + 176703849 + 176703849 + 176703849
    unfold t
    omega
  have valid : ∀ j ∈ ([21811420, 21822460, 21884394, 21963370, 22055044, 22115230, 22177870, 22372800, 22498234, 22610434] : List ℕ), covered (4*j + 13293^2 + 13293^2 + 13293^2) 18432 := by
    refine List.forall_mem_cons.mpr ⟨⟨15203,14697,13047,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨15297,14707,12927,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨15125,14773,13063,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨15003,14837,13143,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨14999,14901,13089,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨15357,14887,12693,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨15123,14937,12923,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨14957,14903,13183,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨14949,14949,13159,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨15179,15129,12699,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1071) (u:=13292) (l:=[21811420, 21822460, 21884394, 21963370, 22055044, 22115230, 22177870, 22372800, 22498234, 22610434]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok64S3r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
