import Panels
namespace Micic
theorem ok65S14r2 : panelOK 16809 16809 16808 1126 27290792 4080384 0 [27448068, 27471894, 28095504, 28313541, 29614599, 30162879, 30326658, 30778938, 31127913, 31238403, 31363899] = true := by decide +kernel
theorem cover65S14r2 (k : ℕ) (p : 956756992 < k) (q : k ≤ 973078528) (r : k%4 = 2)  : covered k 24576 := by
  let t := (k-847593826)/4
  have eq : k = 4*t + 16809^2 + 16809^2 + 16808^2 := by
    change k = 4*t + 282542481 + 282542481 + 282508864
    unfold t
    omega
  have valid : ∀ j ∈ ([27448068, 27471894, 28095504, 28313541, 29614599, 30162879, 30326658, 30778938, 31127913, 31238403, 31363899] : List ℕ), covered (4*j + 16809^2 + 16809^2 + 16808^2) 24576 := by
    refine List.forall_mem_cons.mpr ⟨⟨18819,18579,16064,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18543,18348,16643,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18684,18531,16355,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18599,18270,16767,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨19011,18999,15610,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18786,18589,16425,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18687,18533,16620,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18635,18537,16728,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18729,18594,16601,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18738,18675,16513,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨19001,18795,16086,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1126) (u:=16808) (l:=[27448068, 27471894, 28095504, 28313541, 29614599, 30162879, 30326658, 30778938, 31127913, 31238403, 31363899]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok65S14r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
