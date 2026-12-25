import Panels
namespace Micic
theorem ok65S11r3 : panelOK 16121 16121 16121 1167 26274268 6000000 (oddMask 22) [26317240, 26435140, 26582266, 26623786, 26734000, 26867236, 27214726, 27356236, 27655210, 27726820, 27750448, 27762616, 27778150, 27791170, 27927250, 27974830, 28165036, 28251226, 28285906, 28292506, 28358226, 28466020, 28556446, 28572460, 28588096, 28678546, 28727314, 28737190, 28796896, 29020600, 29225592, 29286180, 29696220, 29789356, 29796316, 29861926, 29964868, 29975026, 30010726, 30120166, 30157600, 30233740, 30261616, 30361066, 30367866, 30372946, 30390250, 30435016, 30465280, 30467578, 30473740, 30539980, 30651466, 30706390, 30905596, 30995050, 31180126, 31423960, 31686868, 31773796, 31805110, 32057650, 32076790, 32201866, 32219380, 32223256] = true := by decide +kernel
theorem cover65S11r3 (k : ℕ) (p : 884756992 < k) (q : k ≤ 908756992) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 24576 := by
  let t := (k-779659923)/4
  have eq : k = 4*t + 16121^2 + 16121^2 + 16121^2 := by
    change k = 4*t + 259886641 + 259886641 + 259886641
    unfold t
    omega
  have valid : ∀ j ∈ ([26317240, 26435140, 26582266, 26623786, 26734000, 26867236, 27214726, 27356236, 27655210, 27726820, 27750448, 27762616, 27778150, 27791170, 27927250, 27974830, 28165036, 28251226, 28285906, 28292506, 28358226, 28466020, 28556446, 28572460, 28588096, 28678546, 28727314, 28737190, 28796896, 29020600, 29225592, 29286180, 29696220, 29789356, 29796316, 29861926, 29964868, 29975026, 30010726, 30120166, 30157600, 30233740, 30261616, 30361066, 30367866, 30372946, 30390250, 30435016, 30465280, 30467578, 30473740, 30539980, 30651466, 30706390, 30905596, 30995050, 31180126, 31423960, 31686868, 31773796, 31805110, 32057650, 32076790, 32201866, 32219380, 32223256] : List ℕ), covered (4*j + 16121^2 + 16121^2 + 16121^2) 24576 := by
    refine List.forall_mem_cons.mpr ⟨⟨17809,17739,15909,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17955,17723,15777,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17799,17725,15969,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17931,17841,15695,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17891,17529,16101,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17829,17745,15949,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17919,17679,15965,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17883,17597,16113,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18141,17811,15619,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17863,17703,16065,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18027,17535,16069,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18157,17847,15573,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17919,17721,15989,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17975,17613,16047,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17871,17831,15939,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17913,17655,16093,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17877,17857,15933,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17949,17735,15999,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18129,18075,15409,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18171,17565,15941,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17935,17849,15901,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17995,17937,15747,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18231,17511,15965,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17813,17805,16113,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18099,17895,15691,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18129,17625,15971,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18051,17723,15957,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18329,18249,15021,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17913,17897,15927,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18069,17949,15719,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17941,17849,16003,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17947,17803,16055,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17963,17795,16097,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17901,17875,16089,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18453,17953,15363,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17997,17953,15903,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18155,17751,15963,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18297,17487,16093,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18069,17779,16035,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18057,17877,15953,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18237,17585,16077,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18339,18111,15371,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18183,18047,15633,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18051,17885,15981,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18031,17845,16049,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18151,17709,16065,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18111,18111,15659,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18145,17889,15879,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18229,17661,16041,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18325,18117,15411,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18099,17931,15889,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18051,17969,15909,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18415,17979,15489,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18189,18171,15539,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18067,18057,15837,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18181,18099,15669,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18321,18235,15369,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18087,17937,16015,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18015,17951,16113,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18123,18097,15837,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18117,18045,15907,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18225,18203,15633,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18081,18021,16009,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18103,18027,15993,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18411,18131,15519,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18279,17759,16095,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1167) (u:=16120) (l:=[26317240, 26435140, 26582266, 26623786, 26734000, 26867236, 27214726, 27356236, 27655210, 27726820, 27750448, 27762616, 27778150, 27791170, 27927250, 27974830, 28165036, 28251226, 28285906, 28292506, 28358226, 28466020, 28556446, 28572460, 28588096, 28678546, 28727314, 28737190, 28796896, 29020600, 29225592, 29286180, 29696220, 29789356, 29796316, 29861926, 29964868, 29975026, 30010726, 30120166, 30157600, 30233740, 30261616, 30361066, 30367866, 30372946, 30390250, 30435016, 30465280, 30467578, 30473740, 30539980, 30651466, 30706390, 30905596, 30995050, 31180126, 31423960, 31686868, 31773796, 31805110, 32057650, 32076790, 32201866, 32219380, 32223256]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok65S11r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
