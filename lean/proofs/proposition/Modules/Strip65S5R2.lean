import Panels
namespace Micic
theorem ok65S5r2 : panelOK 14661 14661 14660 1178 23987888 6000000 0 [28884579, 29631390] = true := by decide +kernel
theorem cover65S5r2 (k : ℕ) (p : 740756992 < k) (q : k ≤ 764756992) (r : k%4 = 2)  : covered k 24576 := by
  let t := (k-644805442)/4
  have eq : k = 4*t + 14661^2 + 14661^2 + 14660^2 := by
    change k = 4*t + 214944921 + 214944921 + 214915600
    unfold t
    omega
  have valid : ∀ j ∈ ([28884579, 29631390] : List ℕ), covered (4*j + 14661^2 + 14661^2 + 14660^2) 24576 := by
    refine List.forall_mem_cons.mpr ⟨⟨16578,16465,14643,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16917,16857,13892,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1178) (u:=14660) (l:=[28884579, 29631390]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok65S5r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
