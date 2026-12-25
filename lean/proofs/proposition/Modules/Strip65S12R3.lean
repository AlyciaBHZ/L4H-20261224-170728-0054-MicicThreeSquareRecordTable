import Panels
namespace Micic
theorem ok65S12r3 : panelOK 16353 16353 16353 1165 26623792 6000000 (oddMask 22) [26647444, 26654344, 26654632, 26668840, 26744644, 26757150, 26769550, 26842224, 26864500, 27014254, 27071410, 27075172, 27105430, 27125610, 27189384, 27233760, 27433780, 27435324, 27488604, 27536764, 27743584, 27807150, 27895570, 27933664, 27975640, 28314640, 28330654, 28346140, 28357552, 28872790, 29060770, 29078794, 29133700, 29218144, 29346460, 29357680, 29443174, 29476174, 29575534, 29772010, 29794834, 29895610, 29930410, 29968690, 30139234, 30153490, 30334450, 30390550, 30423792, 30423900, 30440814, 30441820, 30479320, 30530434, 30682744, 30838874, 30962704, 30990394, 31005384, 31158300, 31158814, 31240960, 31318990, 31463374, 31488340, 31516720, 31563730, 31613914, 31732032, 31954108, 31958344, 32010190, 32034730, 32062450, 32102920, 32110224, 32110654, 32125624, 32131330, 32155600, 32167354, 32232340, 32582200, 32597620] = true := by decide +kernel
theorem cover65S12r3 (k : ℕ) (p : 908756992 < k) (q : k ≤ 932756992) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 24576 := by
  let t := (k-802261827)/4
  have eq : k = 4*t + 16353^2 + 16353^2 + 16353^2 := by
    change k = 4*t + 267420609 + 267420609 + 267420609
    unfold t
    omega
  have valid : ∀ j ∈ ([26647444, 26654344, 26654632, 26668840, 26744644, 26757150, 26769550, 26842224, 26864500, 27014254, 27071410, 27075172, 27105430, 27125610, 27189384, 27233760, 27433780, 27435324, 27488604, 27536764, 27743584, 27807150, 27895570, 27933664, 27975640, 28314640, 28330654, 28346140, 28357552, 28872790, 29060770, 29078794, 29133700, 29218144, 29346460, 29357680, 29443174, 29476174, 29575534, 29772010, 29794834, 29895610, 29930410, 29968690, 30139234, 30153490, 30334450, 30390550, 30423792, 30423900, 30440814, 30441820, 30479320, 30530434, 30682744, 30838874, 30962704, 30990394, 31005384, 31158300, 31158814, 31240960, 31318990, 31463374, 31488340, 31516720, 31563730, 31613914, 31732032, 31954108, 31958344, 32010190, 32034730, 32062450, 32102920, 32110224, 32110654, 32125624, 32131330, 32155600, 32167354, 32232340, 32582200, 32597620] : List ℕ), covered (4*j + 16353^2 + 16353^2 + 16353^2) 24576 := by
    refine List.forall_mem_cons.mpr ⟨⟨18173,17865,16107,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18291,17661,16199,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18035,17793,16341,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18309,18059,15735,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18027,18007,16125,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18077,18067,16003,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18249,18075,15799,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18007,17993,16175,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18111,17995,16059,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18129,17929,16131,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18147,18067,15963,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18087,17815,16311,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18399,17905,15861,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18253,17737,16217,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18055,17873,16297,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18355,17929,15901,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18189,18001,16035,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18121,17939,16181,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18169,18121,15929,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18249,18081,15889,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18231,18129,15881,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18091,17989,16205,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18105,18069,16111,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18309,17649,16349,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18045,17969,16299,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18223,18027,16077,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18243,18213,15845,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18105,18101,16131,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18285,18219,15793,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18441,17655,16309,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18387,18297,15673,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18399,18029,15969,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18297,17817,16327,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18261,18261,15881,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18303,17853,16307,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18219,17969,16275,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18359,17841,16269,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18355,18123,15963,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18239,18129,16101,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18321,18025,16149,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18291,18191,15999,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18471,18195,15799,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18435,17899,16179,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18189,18121,16215,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18327,18145,16053,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18321,18165,16039,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18291,18139,16125,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18395,18141,16011,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18271,18215,16073,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18391,18035,16139,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18235,18017,16337,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18249,18059,16275,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18513,18313,15687,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18375,17897,16323,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18369,18111,16111,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18265,18263,16077,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18249,18229,16149,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18435,18117,16067,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18317,18215,16093,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18215,18149,16301,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18447,18257,15915,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18567,18413,15603,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18267,18127,16287,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18483,17997,16205,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18203,18183,16317,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18363,18177,16147,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18369,18169,16155,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18425,18417,15813,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18529,18235,15917,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18243,18221,16287,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18569,17949,16221,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18471,18305,15939,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18243,18203,16317,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18267,18257,16233,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18609,18295,15801,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18581,18281,15851,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18563,18435,15693,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18387,18285,16073,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18325,18201,16239,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18393,18247,16113,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18441,18221,16089,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18399,18069,16315,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18345,18139,16341,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18469,18261,16065,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1165) (u:=16352) (l:=[26647444, 26654344, 26654632, 26668840, 26744644, 26757150, 26769550, 26842224, 26864500, 27014254, 27071410, 27075172, 27105430, 27125610, 27189384, 27233760, 27433780, 27435324, 27488604, 27536764, 27743584, 27807150, 27895570, 27933664, 27975640, 28314640, 28330654, 28346140, 28357552, 28872790, 29060770, 29078794, 29133700, 29218144, 29346460, 29357680, 29443174, 29476174, 29575534, 29772010, 29794834, 29895610, 29930410, 29968690, 30139234, 30153490, 30334450, 30390550, 30423792, 30423900, 30440814, 30441820, 30479320, 30530434, 30682744, 30838874, 30962704, 30990394, 31005384, 31158300, 31158814, 31240960, 31318990, 31463374, 31488340, 31516720, 31563730, 31613914, 31732032, 31954108, 31958344, 32010190, 32034730, 32062450, 32102920, 32110224, 32110654, 32125624, 32131330, 32155600, 32167354, 32232340, 32582200, 32597620]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok65S12r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
