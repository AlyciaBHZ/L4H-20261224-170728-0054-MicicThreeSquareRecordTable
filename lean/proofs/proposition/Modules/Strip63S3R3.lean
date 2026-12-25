import Panels
namespace Micic
theorem ok63S3r3 : panelOK 12349 12349 12349 1092 20280730 1660800 (oddMask 22) [20508316, 20788816, 20816686, 21054070, 21179848, 21488500, 21537486] = true := by decide +kernel
theorem cover63S3r3 (k : ℕ) (p : 538616320 < k) (q : k ≤ 545259520) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 17408 := by
  let t := (k-457493403)/4
  have eq : k = 4*t + 12349^2 + 12349^2 + 12349^2 := by
    change k = 4*t + 152497801 + 152497801 + 152497801
    unfold t
    omega
  have valid : ∀ j ∈ ([20508316, 20788816, 20816686, 21054070, 21179848, 21488500, 21537486] : List ℕ), covered (4*j + 12349^2 + 12349^2 + 12349^2) 17408 := by
    refine List.forall_mem_cons.mpr ⟨⟨14159,14025,11931,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨14175,14059,11919,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨14139,13945,12099,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨14377,13665,12177,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨14049,14013,12185,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨14099,14019,12171,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨14089,13901,12325,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1092) (u:=12348) (l:=[20508316, 20788816, 20816686, 21054070, 21179848, 21488500, 21537486]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok63S3r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
