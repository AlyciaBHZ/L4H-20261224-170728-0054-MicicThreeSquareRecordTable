import Panels
namespace Micic
theorem ok64S0r3 : panelOK 12429 12429 12429 1199 20454850 6000000 (oddMask 22) [21014026, 21148936, 23165806, 26417086] = true := by decide +kernel
theorem cover64S0r3 (k : ℕ) (p : 545259520 < k) (q : k ≤ 569259520) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 18432 := by
  let t := (k-463440123)/4
  have eq : k = 4*t + 12429^2 + 12429^2 + 12429^2 := by
    change k = 4*t + 154480041 + 154480041 + 154480041
    unfold t
    omega
  have valid : ∀ j ∈ ([21014026, 21148936, 23165806, 26417086] : List ℕ), covered (4*j + 12429^2 + 12429^2 + 12429^2) 18432 := by
    refine List.forall_mem_cons.mpr ⟨⟨14487,14293,11547,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨14129,13995,12351,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨14225,14169,12369,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨14741,14715,11631,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1199) (u:=12428) (l:=[21014026, 21148936, 23165806, 26417086]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok64S0r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
