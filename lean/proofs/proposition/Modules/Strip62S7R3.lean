import Panels
namespace Micic
theorem ok62S7r3 : panelOK 11009 11009 11009 1215 18210304 6000000 (oddMask 22) [22122370] = true := by decide +kernel
theorem cover62S7r3 (k : ℕ) (p : 436435456 < k) (q : k ≤ 460435456) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 16384 := by
  let t := (k-363594243)/4
  have eq : k = 4*t + 11009^2 + 11009^2 + 11009^2 := by
    change k = 4*t + 121198081 + 121198081 + 121198081
    unfold t
    omega
  have valid : ∀ j ∈ ([22122370] : List ℕ), covered (4*j + 11009^2 + 11009^2 + 11009^2) 16384 := by
    refine List.forall_mem_cons.mpr ⟨⟨13011,12849,10849,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1215) (u:=11008) (l:=[22122370]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok62S7r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
