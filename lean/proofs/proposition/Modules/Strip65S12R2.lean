import Panels
namespace Micic
theorem ok65S12r2 : panelOK 16353 16353 16352 1165 26631968 6000000 0 [29431335] = true := by decide +kernel
theorem cover65S12r2 (k : ℕ) (p : 908756992 < k) (q : k ≤ 932756992) (r : k%4 = 2)  : covered k 24576 := by
  let t := (k-802229122)/4
  have eq : k = 4*t + 16353^2 + 16353^2 + 16352^2 := by
    change k = 4*t + 267420609 + 267420609 + 267387904
    unfold t
    omega
  have valid : ∀ j ∈ ([29431335] : List ℕ), covered (4*j + 16353^2 + 16353^2 + 16352^2) 24576 := by
    refine List.forall_mem_cons.mpr ⟨⟨18299,18294,15825,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1165) (u:=16352) (l:=[29431335]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok65S12r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
