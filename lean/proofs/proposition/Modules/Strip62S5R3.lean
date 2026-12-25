import Panels
namespace Micic
theorem ok62S5r3 : panelOK 10329 10329 10329 1224 17092684 6000000 (oddMask 22) [22767250] = true := by decide +kernel
theorem cover62S5r3 (k : ℕ) (p : 388435456 < k) (q : k ≤ 412435456) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 16384 := by
  let t := (k-320064723)/4
  have eq : k = 4*t + 10329^2 + 10329^2 + 10329^2 := by
    change k = 4*t + 106688241 + 106688241 + 106688241
    unfold t
    omega
  have valid : ∀ j ∈ ([22767250] : List ℕ), covered (4*j + 10329^2 + 10329^2 + 10329^2) 16384 := by
    refine List.forall_mem_cons.mpr ⟨⟨12429,12371,10179,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1224) (u:=10328) (l:=[22767250]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok62S5r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
