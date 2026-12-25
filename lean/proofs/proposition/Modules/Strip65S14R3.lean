import Panels
namespace Micic
theorem ok65S14r3 : panelOK 16809 16809 16809 1126 27282388 4080384 (oddMask 22) [27298300, 27339196, 27431706, 27491086, 27527770, 27559330, 27564730, 27579910, 27583900, 27592066, 27751906, 27782476, 27797260, 27862706, 27964416, 27969216, 27971686, 28014586, 28027750, 28071466, 28139986, 28169026, 28174666, 28211320, 28242316, 28260400, 28280656, 28396936, 28400746, 28414480, 28416316, 28430536, 28459090, 28537746, 28560540, 28573996, 28613856, 28657126, 28669696, 28673860, 28692136, 28779690, 28810486, 28817506, 28830070, 28833082, 28857676, 28891896, 29016766, 29018638, 29049166, 29102090, 29120320, 29121240, 29165560, 29231686, 29241286, 29258218, 29275528, 29294920, 29308066, 29356156, 29447830, 29448820, 29466030, 29496396, 29515816, 29519836, 29677126, 29693550, 29714740, 29825890, 29884030, 29929630, 29946876, 30059518, 30097650, 30238180, 30292060, 30361468, 30383866, 30395280, 30396160, 30436096, 30443680, 30558088, 30596326, 30620410, 30665536, 30677650, 30704380, 30711820, 30734260, 30737614, 30742156, 30788710, 30864156, 30877996, 30909598, 30914158, 30943990, 30974686, 30982936, 31071520, 31125030, 31229806, 31303564, 31305940, 31308526, 31352326] = true := by decide +kernel
theorem cover65S14r3 (k : ℕ) (p : 956756992 < k) (q : k ≤ 973078528) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 24576 := by
  let t := (k-847627443)/4
  have eq : k = 4*t + 16809^2 + 16809^2 + 16809^2 := by
    change k = 4*t + 282542481 + 282542481 + 282542481
    unfold t
    omega
  have valid : ∀ j ∈ ([27298300, 27339196, 27431706, 27491086, 27527770, 27559330, 27564730, 27579910, 27583900, 27592066, 27751906, 27782476, 27797260, 27862706, 27964416, 27969216, 27971686, 28014586, 28027750, 28071466, 28139986, 28169026, 28174666, 28211320, 28242316, 28260400, 28280656, 28396936, 28400746, 28414480, 28416316, 28430536, 28459090, 28537746, 28560540, 28573996, 28613856, 28657126, 28669696, 28673860, 28692136, 28779690, 28810486, 28817506, 28830070, 28833082, 28857676, 28891896, 29016766, 29018638, 29049166, 29102090, 29120320, 29121240, 29165560, 29231686, 29241286, 29258218, 29275528, 29294920, 29308066, 29356156, 29447830, 29448820, 29466030, 29496396, 29515816, 29519836, 29677126, 29693550, 29714740, 29825890, 29884030, 29929630, 29946876, 30059518, 30097650, 30238180, 30292060, 30361468, 30383866, 30395280, 30396160, 30436096, 30443680, 30558088, 30596326, 30620410, 30665536, 30677650, 30704380, 30711820, 30734260, 30737614, 30742156, 30788710, 30864156, 30877996, 30909598, 30914158, 30943990, 30974686, 30982936, 31071520, 31125030, 31229806, 31303564, 31305940, 31308526, 31352326] : List ℕ), covered (4*j + 16809^2 + 16809^2 + 16809^2) 24576 := by
    refine List.forall_mem_cons.mpr ⟨⟨18699,18531,16241,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18477,18473,16563,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18691,18319,16505,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18515,18489,16521,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18651,18569,16281,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18523,18375,16647,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18615,18537,16363,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18753,18315,16457,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18523,18345,16683,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18507,18267,16787,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18555,18461,16539,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18683,18453,16407,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18657,18265,16647,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18651,18271,16655,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18575,18419,16589,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18701,18335,16541,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18705,18369,16499,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18609,18595,16359,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18553,18525,16503,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18693,18207,16703,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18717,18263,16623,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18827,18213,16557,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18729,18525,16321,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18727,18315,16563,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18695,18549,16341,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18645,18617,16323,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18659,18381,16575,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18729,18711,16135,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18653,18603,16347,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18621,18589,16401,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18861,18519,16205,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18639,18555,16421,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18483,18435,16733,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18727,18347,16567,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18605,18383,16667,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18599,18495,16551,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18751,18529,16345,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18565,18321,16791,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18701,18699,16215,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18669,18419,16569,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18587,18297,16797,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18709,18361,16601,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18525,18369,16801,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18705,18371,16599,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18597,18555,16517,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18567,18539,16569,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18761,18501,16395,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18887,18817,15887,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18951,18691,15975,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18591,18367,16755,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18597,18417,16697,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18621,18521,16561,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18759,18519,16409,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18709,18559,16421,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18629,18339,16761,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18621,18465,16639,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18693,18467,16557,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18605,18357,16779,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18679,18333,16725,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18741,18731,16209,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18687,18363,16687,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18691,18519,16515,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18735,18223,16803,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18711,18279,16769,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18779,18589,16349,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18695,18571,16469,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18927,18297,16513,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18693,18307,16767,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18743,18723,16263,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18641,18511,16621,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18657,18405,16723,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18867,18855,15983,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18615,18597,16577,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18687,18387,16735,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18721,18641,16415,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18837,18411,16555,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18787,18493,16525,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18921,18579,16291,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18759,18689,16359,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18801,18365,16683,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨19251,18709,15765,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18875,18707,16217,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18675,18583,16587,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18771,18519,16555,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18569,18549,16749,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18663,18465,16751,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18973,18903,15897,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18863,18465,16533,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18847,18513,16503,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨19029,18579,16219,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18741,18429,16721,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨19273,17595,17013,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨19161,18341,16341,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18885,18507,16475,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18839,18411,16635,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18993,18195,16703,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18683,18427,16807,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18921,18265,16719,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18741,18627,16525,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18625,18549,16743,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18799,18549,16551,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18843,18303,16777,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨19005,18851,15969,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18885,18867,16103,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18791,18779,16321,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18849,18725,16329,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨19097,17679,17193,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18921,18711,16271,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18639,18525,16801,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18861,18395,16701,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1126) (u:=16808) (l:=[27298300, 27339196, 27431706, 27491086, 27527770, 27559330, 27564730, 27579910, 27583900, 27592066, 27751906, 27782476, 27797260, 27862706, 27964416, 27969216, 27971686, 28014586, 28027750, 28071466, 28139986, 28169026, 28174666, 28211320, 28242316, 28260400, 28280656, 28396936, 28400746, 28414480, 28416316, 28430536, 28459090, 28537746, 28560540, 28573996, 28613856, 28657126, 28669696, 28673860, 28692136, 28779690, 28810486, 28817506, 28830070, 28833082, 28857676, 28891896, 29016766, 29018638, 29049166, 29102090, 29120320, 29121240, 29165560, 29231686, 29241286, 29258218, 29275528, 29294920, 29308066, 29356156, 29447830, 29448820, 29466030, 29496396, 29515816, 29519836, 29677126, 29693550, 29714740, 29825890, 29884030, 29929630, 29946876, 30059518, 30097650, 30238180, 30292060, 30361468, 30383866, 30395280, 30396160, 30436096, 30443680, 30558088, 30596326, 30620410, 30665536, 30677650, 30704380, 30711820, 30734260, 30737614, 30742156, 30788710, 30864156, 30877996, 30909598, 30914158, 30943990, 30974686, 30982936, 31071520, 31125030, 31229806, 31303564, 31305940, 31308526, 31352326]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok65S14r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
