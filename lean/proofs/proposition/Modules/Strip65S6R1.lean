import Panels
namespace Micic
theorem ok65S6r1 : panelOK 14917 14916 14916 1174 24316498 6000000 0 [28772898, 29651718] = true := by decide +kernel
theorem cover65S6r1 (k : ℕ) (p : 764756992 < k) (q : k ≤ 788756992) (r : k%4 = 1)  : covered k 24576 := by
  let t := (k-667491001)/4
  have eq : k = 4*t + 14917^2 + 14916^2 + 14916^2 := by
    change k = 4*t + 222516889 + 222487056 + 222487056
    unfold t
    omega
  have valid : ∀ j ∈ ([28772898, 29651718] : List ℕ), covered (4*j + 14917^2 + 14916^2 + 14916^2) 24576 := by
    refine List.forall_mem_cons.mpr ⟨⟨16850,16773,14742,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17097,16992,14320,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1174) (u:=14916) (l:=[28772898, 29651718]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok65S6r1) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
