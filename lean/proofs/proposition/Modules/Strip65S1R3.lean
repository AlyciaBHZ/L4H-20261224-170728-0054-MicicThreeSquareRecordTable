import Panels
namespace Micic
theorem ok65S1r3 : panelOK 13609 13609 13609 1186 22285588 6000000 (oddMask 22) [22745020, 24175630, 24752398, 25165216, 25191142, 26146486, 26314096, 26525266, 27323956, 27775090] = true := by decide +kernel
theorem cover65S1r3 (k : ℕ) (p : 644756992 < k) (q : k ≤ 668756992) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 24576 := by
  let t := (k-555614643)/4
  have eq : k = 4*t + 13609^2 + 13609^2 + 13609^2 := by
    change k = 4*t + 185204881 + 185204881 + 185204881
    unfold t
    omega
  have valid : ∀ j ∈ ([22745020, 24175630, 24752398, 25165216, 25191142, 26146486, 26314096, 26525266, 27323956, 27775090] : List ℕ), covered (4*j + 13609^2 + 13609^2 + 13609^2) 24576 := by
    refine List.forall_mem_cons.mpr ⟨⟨15533,15003,13425,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨15573,15215,13353,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨15461,15435,13317,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨15459,15449,13365,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨15667,15351,13239,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨15621,15439,13335,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨15633,15407,13383,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨15487,15477,13503,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨15603,15547,13407,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨15609,15561,13451,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1186) (u:=13608) (l:=[22745020, 24175630, 24752398, 25165216, 25191142, 26146486, 26314096, 26525266, 27323956, 27775090]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok65S1r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
