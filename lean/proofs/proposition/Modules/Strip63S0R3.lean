import Panels
namespace Micic
theorem ok63S0r3 : panelOK 11421 11421 11421 1209 18824650 6000000 (oddMask 22) [19097200, 22935016, 22963476] = true := by decide +kernel
theorem cover63S0r3 (k : ℕ) (p : 466616320 < k) (q : k ≤ 490616320) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 17408 := by
  let t := (k-391317723)/4
  have eq : k = 4*t + 11421^2 + 11421^2 + 11421^2 := by
    change k = 4*t + 130439241 + 130439241 + 130439241
    unfold t
    omega
  have valid : ∀ j ∈ ([19097200, 22935016, 22963476] : List ℕ), covered (4*j + 11421^2 + 11421^2 + 11421^2) 17408 := by
    refine List.forall_mem_cons.mpr ⟨⟨13107,12957,11315,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨13389,13295,11271,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨13471,13331,11135,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1209) (u:=11420) (l:=[19097200, 22935016, 22963476]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok63S0r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
