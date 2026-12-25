import Panels
namespace Micic
theorem ok65S13r3 : panelOK 16581 16581 16581 1164 26992078 6000000 (oddMask 22) [27046060, 27081750, 27106306, 27111286, 27137506, 27182950, 27207510, 27277606, 27301980, 27427996, 27478626, 27571426, 27733630, 27920620, 27969420, 28200010, 28299730, 28384336, 28394260, 28580980, 28721286, 28855450, 28872436, 29004646, 29026186, 29131486, 29221216, 29221756, 29226370, 29308426, 29312736, 29334160, 29390926, 29421946, 29438560, 29445556, 29508010, 29601030, 29678440, 29834706, 29934696, 29942620, 30161920, 30180130, 30234256, 30342010, 30492816, 30512446, 30585840, 30585976, 30602256, 31052890, 31094260, 31115560, 31123426, 31198906, 31222270, 31243630, 31279366, 31574386, 31593490, 31617088, 31624186, 31694830, 31763920, 31785130, 31812640, 31896880, 32082526, 32106940, 32582850, 32603656, 32633086, 32642866, 32739256, 32743510, 32762836, 32793456, 32806030, 32818228, 32872336] = true := by decide +kernel
theorem cover65S13r3 (k : ℕ) (p : 932756992 < k) (q : k ≤ 956756992) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 24576 := by
  let t := (k-824788683)/4
  have eq : k = 4*t + 16581^2 + 16581^2 + 16581^2 := by
    change k = 4*t + 274929561 + 274929561 + 274929561
    unfold t
    omega
  have valid : ∀ j ∈ ([27046060, 27081750, 27106306, 27111286, 27137506, 27182950, 27207510, 27277606, 27301980, 27427996, 27478626, 27571426, 27733630, 27920620, 27969420, 28200010, 28299730, 28384336, 28394260, 28580980, 28721286, 28855450, 28872436, 29004646, 29026186, 29131486, 29221216, 29221756, 29226370, 29308426, 29312736, 29334160, 29390926, 29421946, 29438560, 29445556, 29508010, 29601030, 29678440, 29834706, 29934696, 29942620, 30161920, 30180130, 30234256, 30342010, 30492816, 30512446, 30585840, 30585976, 30602256, 31052890, 31094260, 31115560, 31123426, 31198906, 31222270, 31243630, 31279366, 31574386, 31593490, 31617088, 31624186, 31694830, 31763920, 31785130, 31812640, 31896880, 32082526, 32106940, 32582850, 32603656, 32633086, 32642866, 32739256, 32743510, 32762836, 32793456, 32806030, 32818228, 32872336] : List ℕ), covered (4*j + 16581^2 + 16581^2 + 16581^2) 24576 := by
    refine List.forall_mem_cons.mpr ⟨⟨18273,18037,16545,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18337,18283,16205,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18351,18195,16291,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18259,18135,16461,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18391,18015,16449,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18393,18195,16253,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18325,18307,16207,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18501,17925,16441,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18517,18335,15967,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18363,18177,16337,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18301,18115,16481,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18395,17949,16569,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18653,18237,15975,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18471,18471,15941,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18421,18389,16099,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18381,18249,16331,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18273,18257,16455,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18537,18493,15897,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18811,18231,15879,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18291,18221,16509,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18365,18331,16321,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18531,18531,15919,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18243,18243,16573,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18459,18219,16375,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18377,18243,16443,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18595,18531,15879,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18397,18357,16317,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18377,18183,16533,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18635,18537,15837,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18495,18291,16291,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18431,18379,16265,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18483,18345,16247,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18339,18229,16545,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18393,18207,16513,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18609,18209,16269,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18537,18473,16053,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18429,18381,16289,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18493,18223,16405,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18465,18213,16457,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18461,18281,16405,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18719,17995,16441,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18507,18325,16317,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18465,18257,16467,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18681,18279,16199,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18711,18381,16055,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18527,18375,16287,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18499,18439,16265,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18519,18359,16335,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18697,18655,15797,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18405,18279,16561,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18427,18293,16523,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18585,18173,16533,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18487,18465,16323,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18591,18239,16461,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18553,18327,16407,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18423,18407,16473,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18489,18291,16531,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18561,18481,16239,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18603,18483,16193,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18655,18501,16149,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18627,18233,16485,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18813,18071,16455,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18483,18303,16573,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18645,18447,16237,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18525,18357,16483,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18501,18501,16351,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18615,18253,16503,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18633,18233,16515,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18519,18351,16535,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18633,18523,16215,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18793,18725,15853,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18887,18387,16137,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18891,18365,16161,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18609,18321,16535,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18645,18479,16329,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18521,18471,16479,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18543,18417,16517,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18629,18545,16279,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18617,18525,16317,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18611,18585,16257,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18663,18477,16327,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1164) (u:=16580) (l:=[27046060, 27081750, 27106306, 27111286, 27137506, 27182950, 27207510, 27277606, 27301980, 27427996, 27478626, 27571426, 27733630, 27920620, 27969420, 28200010, 28299730, 28384336, 28394260, 28580980, 28721286, 28855450, 28872436, 29004646, 29026186, 29131486, 29221216, 29221756, 29226370, 29308426, 29312736, 29334160, 29390926, 29421946, 29438560, 29445556, 29508010, 29601030, 29678440, 29834706, 29934696, 29942620, 30161920, 30180130, 30234256, 30342010, 30492816, 30512446, 30585840, 30585976, 30602256, 31052890, 31094260, 31115560, 31123426, 31198906, 31222270, 31243630, 31279366, 31574386, 31593490, 31617088, 31624186, 31694830, 31763920, 31785130, 31812640, 31896880, 32082526, 32106940, 32582850, 32603656, 32633086, 32642866, 32739256, 32743510, 32762836, 32793456, 32806030, 32818228, 32872336]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok65S13r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
