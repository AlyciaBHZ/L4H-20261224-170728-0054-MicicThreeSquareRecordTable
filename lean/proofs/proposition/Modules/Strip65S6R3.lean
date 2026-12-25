import Panels
namespace Micic
theorem ok65S6r3 : panelOK 14917 14917 14917 1174 24301582 6000000 (oddMask 22) [24416860, 24456454, 24581980, 24592474, 24928654, 25007404, 25203640, 25497040, 25737274, 25834834, 26030680, 26527264, 26681740, 27191710, 27264814, 27325840, 28171594, 28232464, 28355860, 28423720, 28547650, 28576840, 28786024, 28820344, 28949704, 29368840, 29488174, 29669794, 29815864, 29980690, 30056554] = true := by decide +kernel
theorem cover65S6r3 (k : ℕ) (p : 764756992 < k) (q : k ≤ 788756992) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 24576 := by
  let t := (k-667550667)/4
  have eq : k = 4*t + 14917^2 + 14917^2 + 14917^2 := by
    change k = 4*t + 222516889 + 222516889 + 222516889
    unfold t
    omega
  have valid : ∀ j ∈ ([24416860, 24456454, 24581980, 24592474, 24928654, 25007404, 25203640, 25497040, 25737274, 25834834, 26030680, 26527264, 26681740, 27191710, 27264814, 27325840, 28171594, 28232464, 28355860, 28423720, 28547650, 28576840, 28786024, 28820344, 28949704, 29368840, 29488174, 29669794, 29815864, 29980690, 30056554] : List ℕ), covered (4*j + 14917^2 + 14917^2 + 14917^2) 24576 := by
    refine List.forall_mem_cons.mpr ⟨⟨16793,16533,14487,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16589,16521,14739,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16599,16431,14845,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16749,16701,14369,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16631,16401,14889,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16741,16461,14709,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16649,16599,14685,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16857,16723,14343,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16879,16791,14271,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16899,16791,14261,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16697,16533,14817,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16869,16621,14589,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16737,16503,14893,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16725,16659,14801,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17169,16221,14789,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16803,16523,14883,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16997,16497,14805,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16929,16911,14419,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16815,16701,14809,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16929,16565,14841,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16821,16725,14801,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16883,16857,14583,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16911,16691,14769,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17229,16939,14109,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17291,16881,14121,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17191,16365,14889,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16989,16589,14889,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17021,16701,14751,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16965,16887,14623,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17035,16881,14571,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17013,16815,14683,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1174) (u:=14916) (l:=[24416860, 24456454, 24581980, 24592474, 24928654, 25007404, 25203640, 25497040, 25737274, 25834834, 26030680, 26527264, 26681740, 27191710, 27264814, 27325840, 28171594, 28232464, 28355860, 28423720, 28547650, 28576840, 28786024, 28820344, 28949704, 29368840, 29488174, 29669794, 29815864, 29980690, 30056554]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok65S6r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
