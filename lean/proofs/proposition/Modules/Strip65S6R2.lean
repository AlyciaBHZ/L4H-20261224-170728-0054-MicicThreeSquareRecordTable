import Panels
namespace Micic
theorem ok65S6r2 : panelOK 14917 14917 14916 1174 24309040 6000000 0 [30202906] = true := by decide +kernel
theorem cover65S6r2 (k : ℕ) (p : 764756992 < k) (q : k ≤ 788756992) (r : k%4 = 2)  : covered k 24576 := by
  let t := (k-667520834)/4
  have eq : k = 4*t + 14917^2 + 14917^2 + 14916^2 := by
    change k = 4*t + 222516889 + 222516889 + 222487056
    unfold t
    omega
  have valid : ∀ j ∈ ([30202906] : List ℕ), covered (4*j + 14917^2 + 14917^2 + 14916^2) 24576 := by
    refine List.forall_mem_cons.mpr ⟨⟨16904,16901,14729,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1174) (u:=14916) (l:=[30202906]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok65S6r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
