import Panels
namespace Micic
theorem ok54r2 : panelOK 2969 2969 2968 514 1909944 1179648 0 [1958698] = true := by decide +kernel
theorem cover54r2 (k : ℕ) (p : 34078720 < k) (q : k ≤ 38797312) (r : k%4 = 2)  : covered k 4608 := by
  let t := (k-26438946)/4
  have eq : k = 4*t + 2969^2 + 2969^2 + 2968^2 := by
    change k = 4*t + 8814961 + 8814961 + 8809024
    unfold t
    omega
  have valid : ∀ j ∈ ([1958698] : List ℕ), covered (4*j + 2969^2 + 2969^2 + 2968^2) 4608 := by
    refine List.forall_mem_cons.mpr ⟨⟨3653,3495,2952,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=514) (u:=2968) (l:=[1958698]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok54r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
