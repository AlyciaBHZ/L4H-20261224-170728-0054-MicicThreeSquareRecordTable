import Panels
namespace Micic
theorem ok65S0r3 : panelOK 13333 13333 13333 1189 21862582 6000000 (oddMask 22) [21986410, 22323670, 23866144, 23982970, 24723684, 24925354, 26010790, 27547564] = true := by decide +kernel
theorem cover65S0r3 (k : ℕ) (p : 620756992 < k) (q : k ≤ 644756992) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 24576 := by
  let t := (k-533306667)/4
  have eq : k = 4*t + 13333^2 + 13333^2 + 13333^2 := by
    change k = 4*t + 177768889 + 177768889 + 177768889
    unfold t
    omega
  have valid : ∀ j ∈ ([21986410, 22323670, 23866144, 23982970, 24723684, 24925354, 26010790, 27547564] : List ℕ), covered (4*j + 13333^2 + 13333^2 + 13333^2) 24576 := by
    refine List.forall_mem_cons.mpr ⟨⟨15009,14851,13245,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨15183,15127,12777,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨15105,15057,13187,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨15769,15081,12375,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨15215,15173,13057,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨15585,14663,13233,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨15451,15195,12951,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨15677,15663,12345,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1189) (u:=13332) (l:=[21986410, 22323670, 23866144, 23982970, 24723684, 24925354, 26010790, 27547564]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok65S0r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
