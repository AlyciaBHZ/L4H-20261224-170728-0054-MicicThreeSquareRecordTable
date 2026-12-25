import Panels
namespace Micic
theorem ok65S11r1 : panelOK 16121 16120 16120 1167 26290388 6000000 0 [27255331, 27881803] = true := by decide +kernel
theorem cover65S11r1 (k : ℕ) (p : 884756992 < k) (q : k ≤ 908756992) (r : k%4 = 1)  : covered k 24576 := by
  let t := (k-779595441)/4
  have eq : k = 4*t + 16121^2 + 16120^2 + 16120^2 := by
    change k = 4*t + 259886641 + 259854400 + 259854400
    unfold t
    omega
  have valid : ∀ j ∈ ([27255331, 27881803] : List ℕ), covered (4*j + 16121^2 + 16120^2 + 16120^2) 24576 := by
    refine List.forall_mem_cons.mpr ⟨⟨17838,17664,16075,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17882,17805,15948,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1167) (u:=16120) (l:=[27255331, 27881803]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok65S11r1) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
