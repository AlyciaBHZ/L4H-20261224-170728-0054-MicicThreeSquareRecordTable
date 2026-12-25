import Panels
namespace Micic
theorem ok65S5r3 : panelOK 14661 14661 14661 1178 23980558 6000000 (oddMask 22) [24226516, 24827470, 25113016, 25150588, 25248466, 25288456, 25730650, 26102986, 26119258, 26853256, 27177310, 27222736, 27303376, 27348070, 27489496, 27602080, 27714046, 27732700, 28288876, 28336750, 28426906, 28532110, 28544110, 28629460, 28819066, 29338456, 29361520, 29848440, 29909518, 29925766] = true := by decide +kernel
theorem cover65S5r3 (k : ℕ) (p : 740756992 < k) (q : k ≤ 764756992) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 24576 := by
  let t := (k-644834763)/4
  have eq : k = 4*t + 14661^2 + 14661^2 + 14661^2 := by
    change k = 4*t + 214944921 + 214944921 + 214944921
    unfold t
    omega
  have valid : ∀ j ∈ ([24226516, 24827470, 25113016, 25150588, 25248466, 25288456, 25730650, 26102986, 26119258, 26853256, 27177310, 27222736, 27303376, 27348070, 27489496, 27602080, 27714046, 27732700, 28288876, 28336750, 28426906, 28532110, 28544110, 28629460, 28819066, 29338456, 29361520, 29848440, 29909518, 29925766] : List ℕ), covered (4*j + 14661^2 + 14661^2 + 14661^2) 24576 := by
    refine List.forall_mem_cons.mpr ⟨⟨16287,16287,14533,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16309,16251,14631,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16405,16281,14529,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16395,16233,14599,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16477,16257,14493,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16411,16371,14445,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16431,16419,14429,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16617,16273,14433,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16415,16287,14649,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16575,16481,14349,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16567,16455,14433,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16521,16385,14571,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16791,16519,14115,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16665,16403,14403,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16737,16457,14277,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16701,16651,14109,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16583,16377,14577,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16677,16497,14335,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16581,16465,14559,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16777,16545,14247,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16767,16643,14157,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16665,16647,14287,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16723,16293,14625,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16801,16689,14091,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16773,16393,14493,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16641,16635,14441,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16827,16715,14133,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16687,16577,14525,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16755,16563,14471,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16769,16521,14505,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1178) (u:=14660) (l:=[24226516, 24827470, 25113016, 25150588, 25248466, 25288456, 25730650, 26102986, 26119258, 26853256, 27177310, 27222736, 27303376, 27348070, 27489496, 27602080, 27714046, 27732700, 28288876, 28336750, 28426906, 28532110, 28544110, 28629460, 28819066, 29338456, 29361520, 29848440, 29909518, 29925766]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok65S5r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
