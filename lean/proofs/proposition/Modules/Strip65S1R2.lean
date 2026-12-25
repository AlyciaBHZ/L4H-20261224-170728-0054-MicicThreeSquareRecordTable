import Panels
namespace Micic
theorem ok65S1r2 : panelOK 13609 13609 13608 1186 22292392 6000000 0 [22717853] = true := by decide +kernel
theorem cover65S1r2 (k : ℕ) (p : 644756992 < k) (q : k ≤ 668756992) (r : k%4 = 2)  : covered k 24576 := by
  let t := (k-555587426)/4
  have eq : k = 4*t + 13609^2 + 13609^2 + 13608^2 := by
    change k = 4*t + 185204881 + 185204881 + 185177664
    unfold t
    omega
  have valid : ∀ j ∈ ([22717853] : List ℕ), covered (4*j + 13609^2 + 13609^2 + 13608^2) 24576 := by
    refine List.forall_mem_cons.mpr ⟨⟨15354,15231,13369,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1186) (u:=13608) (l:=[22717853]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok65S1r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
