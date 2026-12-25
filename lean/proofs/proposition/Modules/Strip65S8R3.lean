import Panels
namespace Micic
theorem ok65S8r3 : panelOK 15409 15409 15409 1171 25111288 6000000 (oddMask 22) [25151116, 25237366, 25628506, 25792432, 25807840, 25835500, 25885866, 26067460, 26206540, 26346496, 26451526, 26635456, 26699170, 26699620, 26758696, 26838886, 27153556, 27558540, 27559600, 27997426, 28524010, 28701706, 29025580, 29164336, 29514886, 29522710, 29532600, 29547970, 29633536, 29743060, 30010246, 30018790, 30113776, 30177640, 30243820, 30370456, 30474706, 30484276, 30637168, 30710770, 30771970, 30876166] = true := by decide +kernel
theorem cover65S8r3 (k : ℕ) (p : 812756992 < k) (q : k ≤ 836756992) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 24576 := by
  let t := (k-712311843)/4
  have eq : k = 4*t + 15409^2 + 15409^2 + 15409^2 := by
    change k = 4*t + 237437281 + 237437281 + 237437281
    unfold t
    omega
  have valid : ∀ j ∈ ([25151116, 25237366, 25628506, 25792432, 25807840, 25835500, 25885866, 26067460, 26206540, 26346496, 26451526, 26635456, 26699170, 26699620, 26758696, 26838886, 27153556, 27558540, 27559600, 27997426, 28524010, 28701706, 29025580, 29164336, 29514886, 29522710, 29532600, 29547970, 29633536, 29743060, 30010246, 30018790, 30113776, 30177640, 30243820, 30370456, 30474706, 30484276, 30637168, 30710770, 30771970, 30876166] : List ℕ), covered (4*j + 15409^2 + 15409^2 + 15409^2) 24576 := by
    refine List.forall_mem_cons.mpr ⟨⟨17281,17235,14739,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17397,17003,14883,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17183,16953,15237,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17361,16821,15203,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17277,16815,15307,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17427,17067,14855,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17339,16795,15269,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17259,17049,15101,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17079,17079,15289,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17061,17009,15405,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17127,16993,15363,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17061,17061,15385,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17135,17127,15237,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17225,16923,15363,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17349,16901,15255,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17097,17047,15387,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17215,17169,15159,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17255,16963,15397,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17193,17035,15387,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17357,17103,15183,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17211,17119,15399,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17475,17389,14811,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17283,17207,15285,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17625,16769,15399,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17319,17201,15315,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17311,17151,15381,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17335,17153,15353,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17427,17165,15237,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17511,17185,15129,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17405,17103,15357,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17397,17187,15307,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17365,17277,15243,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17529,17391,14935,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17383,17133,15405,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17391,17261,15261,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17455,17211,15261,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17317,17277,15357,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17487,17287,15153,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17385,17367,15199,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17367,17247,15365,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17391,17359,15219,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17463,17203,15327,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1171) (u:=15408) (l:=[25151116, 25237366, 25628506, 25792432, 25807840, 25835500, 25885866, 26067460, 26206540, 26346496, 26451526, 26635456, 26699170, 26699620, 26758696, 26838886, 27153556, 27558540, 27559600, 27997426, 28524010, 28701706, 29025580, 29164336, 29514886, 29522710, 29532600, 29547970, 29633536, 29743060, 30010246, 30018790, 30113776, 30177640, 30243820, 30370456, 30474706, 30484276, 30637168, 30710770, 30771970, 30876166]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok65S8r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
