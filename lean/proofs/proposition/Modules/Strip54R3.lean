import Panels
namespace Micic
theorem ok54r3 : panelOK 2969 2969 2969 514 1908460 1179648 (oddMask 23) [1917736, 2049160, 2149336, 2685490, 2749246, 2818126] = true := by decide +kernel
theorem cover54r3 (k : ℕ) (p : 34078720 < k) (q : k ≤ 38797312) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 4608 := by
  let t := (k-26444883)/4
  have eq : k = 4*t + 2969^2 + 2969^2 + 2969^2 := by
    change k = 4*t + 8814961 + 8814961 + 8814961
    unfold t
    omega
  have valid : ∀ j ∈ ([1917736, 2049160, 2149336, 2685490, 2749246, 2818126] : List ℕ), covered (4*j + 2969^2 + 2969^2 + 2969^2) 4608 := by
    refine List.forall_mem_cons.mpr ⟨⟨3629,3525,2919,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨3681,3519,2951,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨3711,3541,2955,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨3845,3843,2763,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨3885,3771,2851,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨3897,3783,2867,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=514) (u:=2968) (l:=[1917736, 2049160, 2149336, 2685490, 2749246, 2818126]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok54r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
