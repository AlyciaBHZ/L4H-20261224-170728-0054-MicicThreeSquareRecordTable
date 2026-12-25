import Panels
namespace Micic
theorem ok65S12r1 : panelOK 16353 16352 16352 1165 26640144 6000000 0 [29758700] = true := by decide +kernel
theorem cover65S12r1 (k : ℕ) (p : 908756992 < k) (q : k ≤ 932756992) (r : k%4 = 1)  : covered k 24576 := by
  let t := (k-802196417)/4
  have eq : k = 4*t + 16353^2 + 16352^2 + 16352^2 := by
    change k = 4*t + 267420609 + 267387904 + 267387904
    unfold t
    omega
  have valid : ∀ j ∈ ([29758700] : List ℕ), covered (4*j + 16353^2 + 16352^2 + 16352^2) 24576 := by
    refine List.forall_mem_cons.mpr ⟨⟨18147,18078,16282,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1165) (u:=16352) (l:=[29758700]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok65S12r1) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
