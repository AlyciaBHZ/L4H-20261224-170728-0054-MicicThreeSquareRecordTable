import Panels
namespace Micic
theorem ok65S10r3 : panelOK 15889 15889 15889 1168 25844008 6000000 (oddMask 22) [26184466, 26365096, 26407336, 26442106, 26532670, 26561680, 26614240, 26682106, 26936580, 27010786, 27671566, 27924996, 28071736, 28342486, 28361890, 28647370, 28668880, 28686106, 29103100, 29153056, 29177950, 29213050, 29310730, 29392840, 29399926, 29574156, 29588356, 29626570, 29686600, 29790940, 30652576, 30761400, 30770230, 30962356, 31129390, 31421686, 31435960, 31609126, 31790920] = true := by decide +kernel
theorem cover65S10r3 (k : ℕ) (p : 860756992 < k) (q : k ≤ 884756992) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 24576 := by
  let t := (k-757380963)/4
  have eq : k = 4*t + 15889^2 + 15889^2 + 15889^2 := by
    change k = 4*t + 252460321 + 252460321 + 252460321
    unfold t
    omega
  have valid : ∀ j ∈ ([26184466, 26365096, 26407336, 26442106, 26532670, 26561680, 26614240, 26682106, 26936580, 27010786, 27671566, 27924996, 28071736, 28342486, 28361890, 28647370, 28668880, 28686106, 29103100, 29153056, 29177950, 29213050, 29310730, 29392840, 29399926, 29574156, 29588356, 29626570, 29686600, 29790940, 30652576, 30761400, 30770230, 30962356, 31129390, 31421686, 31435960, 31609126, 31790920] : List ℕ), covered (4*j + 15889^2 + 15889^2 + 15889^2) 24576 := by
    refine List.forall_mem_cons.mpr ⟨⟨17961,17241,15565,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17613,17553,15637,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17667,17587,15543,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17751,17619,15415,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17677,17283,15885,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17649,17589,15581,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17667,17403,15775,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17931,17565,15299,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17789,17501,15569,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17711,17331,15855,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17715,17499,15749,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17701,17665,15611,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17859,17651,15465,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17769,17555,15711,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17769,17559,15709,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17889,17379,15809,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17949,17571,15529,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17933,17307,15843,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17841,17841,15401,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17871,17839,15375,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17817,17757,15535,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17855,17583,15693,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17979,17701,15429,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17753,17685,15717,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17841,17805,15481,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17843,17677,15647,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17851,17619,15705,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18153,17447,15555,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17763,17763,15655,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17811,17739,15641,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17811,17705,15789,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17897,17723,15685,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17981,17889,15399,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17953,17607,15777,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18039,17581,15729,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17793,17767,15837,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17811,17811,15769,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18139,17745,15489,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17929,17889,15591,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1168) (u:=15888) (l:=[26184466, 26365096, 26407336, 26442106, 26532670, 26561680, 26614240, 26682106, 26936580, 27010786, 27671566, 27924996, 28071736, 28342486, 28361890, 28647370, 28668880, 28686106, 29103100, 29153056, 29177950, 29213050, 29310730, 29392840, 29399926, 29574156, 29588356, 29626570, 29686600, 29790940, 30652576, 30761400, 30770230, 30962356, 31129390, 31421686, 31435960, 31609126, 31790920]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok65S10r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
