import Panels
namespace Micic
theorem ok65S9r3 : panelOK 15649 15649 15649 1170 25520848 6000000 (oddMask 22) [25570548, 25981108, 26036260, 26043226, 26306326, 26586436, 27140656, 27320560, 27476140, 27612028, 27743980, 28037110, 28155976, 28202080, 28616896, 28639186, 28789816, 28961596, 29203660, 29599636, 30055066, 30116506, 30205036, 30232690, 30516730, 30619140, 30636760, 30652426, 30694210, 30866728, 30926200, 30951490] = true := by decide +kernel
theorem cover65S9r3 (k : ℕ) (p : 836756992 < k) (q : k ≤ 860756992) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 24576 := by
  let t := (k-734673603)/4
  have eq : k = 4*t + 15649^2 + 15649^2 + 15649^2 := by
    change k = 4*t + 244891201 + 244891201 + 244891201
    unfold t
    omega
  have valid : ∀ j ∈ ([25570548, 25981108, 26036260, 26043226, 26306326, 26586436, 27140656, 27320560, 27476140, 27612028, 27743980, 28037110, 28155976, 28202080, 28616896, 28639186, 28789816, 28961596, 29203660, 29599636, 30055066, 30116506, 30205036, 30232690, 30516730, 30619140, 30636760, 30652426, 30694210, 30866728, 30926200, 30951490] : List ℕ), covered (4*j + 15649^2 + 15649^2 + 15649^2) 24576 := by
    refine List.forall_mem_cons.mpr ⟨⟨17503,17335,15169,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17471,17355,15237,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17431,17391,15249,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17421,17379,15275,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17421,17321,15375,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17477,17097,15597,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17425,17301,15501,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17499,17451,15271,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17463,17387,15405,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17573,17445,15231,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17643,17595,14993,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17709,17391,15191,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17613,17253,15473,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17481,17351,15519,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17463,17347,15597,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17721,17075,15609,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17583,17463,15353,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17565,17271,15611,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17763,17235,15457,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17457,17457,15607,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17703,17377,15477,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17673,17427,15463,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17631,17469,15475,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17673,17403,15505,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18043,16485,16107,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17663,17537,15415,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17559,17461,15621,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17739,17635,15219,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17615,17613,15393,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17675,17397,15591,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17817,17325,15517,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17577,17495,15603,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1170) (u:=15648) (l:=[25570548, 25981108, 26036260, 26043226, 26306326, 26586436, 27140656, 27320560, 27476140, 27612028, 27743980, 28037110, 28155976, 28202080, 28616896, 28639186, 28789816, 28961596, 29203660, 29599636, 30055066, 30116506, 30205036, 30232690, 30516730, 30619140, 30636760, 30652426, 30694210, 30866728, 30926200, 30951490]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok65S9r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
