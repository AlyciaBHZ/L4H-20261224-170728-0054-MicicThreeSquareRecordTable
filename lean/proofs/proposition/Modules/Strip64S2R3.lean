import Panels
namespace Micic
theorem ok64S2r3 : panelOK 13013 13013 13013 1191 21311254 6000000 (oddMask 22) [21413260, 23733370, 24173494, 25666360, 26710924] = true := by decide +kernel
theorem cover64S2r3 (k : ℕ) (p : 593259520 < k) (q : k ≤ 617259520) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 18432 := by
  let t := (k-508014507)/4
  have eq : k = 4*t + 13013^2 + 13013^2 + 13013^2 := by
    change k = 4*t + 169338169 + 169338169 + 169338169
    unfold t
    omega
  have valid : ∀ j ∈ ([21413260, 23733370, 24173494, 25666360, 26710924] : List ℕ), covered (4*j + 13013^2 + 13013^2 + 13013^2) 18432 := by
    refine List.forall_mem_cons.mpr ⟨⟨14711,14475,12951,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨14781,14701,12975,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨14789,14721,13011,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨14925,14839,12951,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨15267,15155,12333,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1191) (u:=13012) (l:=[21413260, 23733370, 24173494, 25666360, 26710924]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok64S2r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
