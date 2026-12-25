import Panels
namespace Micic
theorem ok65S7r3 : panelOK 15165 15165 15165 1173 24706330 6000000 (oddMask 22) [24715042, 24827872, 24985408, 25496470, 25830138, 25839748, 25953532, 26317882, 26476612, 26746288, 26920522, 27518548, 27552808, 27620428, 27917542, 27942772, 27948448, 28471330, 28608808, 28895842, 29245132, 29355658, 29371258, 29389192, 29733748, 29919718, 29929072, 30241312, 30278622, 30286402, 30491728, 30681268] = true := by decide +kernel
theorem cover65S7r3 (k : ℕ) (p : 788756992 < k) (q : k ≤ 812756992) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 24576 := by
  let t := (k-689931675)/4
  have eq : k = 4*t + 15165^2 + 15165^2 + 15165^2 := by
    change k = 4*t + 229977225 + 229977225 + 229977225
    unfold t
    omega
  have valid : ∀ j ∈ ([24715042, 24827872, 24985408, 25496470, 25830138, 25839748, 25953532, 26317882, 26476612, 26746288, 26920522, 27518548, 27552808, 27620428, 27917542, 27942772, 27948448, 28471330, 28608808, 28895842, 29245132, 29355658, 29371258, 29389192, 29733748, 29919718, 29929072, 30241312, 30278622, 30286402, 30491728, 30681268] : List ℕ), covered (4*j + 15165^2 + 15165^2 + 15165^2) 24576 := by
    refine List.forall_mem_cons.mpr ⟨⟨17049,16899,14579,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16987,16563,15045,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16887,16727,14997,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16869,16815,14987,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16901,16675,15151,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17199,17071,14355,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16899,16719,15121,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16999,16911,14841,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16893,16755,15157,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16941,16755,15139,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17037,16815,14987,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17059,17055,14769,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17049,16785,15091,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17199,16681,15045,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17001,16941,15019,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17275,17073,14553,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17485,16659,14781,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17109,17075,14817,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17283,16827,14917,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17147,17097,14805,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17151,16911,15059,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17279,16779,15075,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17363,17307,14367,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17101,16959,15081,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17253,16813,15117,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17319,17181,14645,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17337,17085,14737,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17301,17199,14689,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17303,16873,15065,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17103,16995,15157,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17073,17067,15137,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17189,17001,15105,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1173) (u:=15164) (l:=[24715042, 24827872, 24985408, 25496470, 25830138, 25839748, 25953532, 26317882, 26476612, 26746288, 26920522, 27518548, 27552808, 27620428, 27917542, 27942772, 27948448, 28471330, 28608808, 28895842, 29245132, 29355658, 29371258, 29389192, 29733748, 29919718, 29929072, 30241312, 30278622, 30286402, 30491728, 30681268]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok65S7r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
