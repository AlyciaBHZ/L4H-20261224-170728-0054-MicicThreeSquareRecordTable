import Block52
import Panels
namespace Micic
theorem ok53r1 : panelOK 2765 2764 2764 478 1559726 1228800 0 [1792594, 2405482] = true := by decide +kernel
theorem cover53r1 (k : ℕ) (p : 29163520 < k) (q : k ≤ 34078720) (r : k%4 = 1)  : covered k 4352 := by
  let t := (k-22924617)/4
  have eq : k = 4*t + 2765^2 + 2764^2 + 2764^2 := by
    change k = 4*t + 7645225 + 7639696 + 7639696
    unfold t
    omega
  have valid : ∀ j ∈ ([1792594, 2405482] : List ℕ), covered (4*j + 2765^2 + 2764^2 + 2764^2) 4352 := by
    refine List.forall_mem_cons.mpr ⟨⟨3437,3330,2682,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨3537,3524,2760,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=478) (u:=2764) (l:=[1792594, 2405482]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok53r1) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
namespace Micic
theorem ok53r2 : panelOK 2765 2765 2764 478 1558344 1228800 0 [2786434] = true := by decide +kernel
theorem cover53r2 (k : ℕ) (p : 29163520 < k) (q : k ≤ 34078720) (r : k%4 = 2)  : covered k 4352 := by
  let t := (k-22930146)/4
  have eq : k = 4*t + 2765^2 + 2765^2 + 2764^2 := by
    change k = 4*t + 7645225 + 7645225 + 7639696
    unfold t
    omega
  have valid : ∀ j ∈ ([2786434] : List ℕ), covered (4*j + 2765^2 + 2765^2 + 2764^2) 4352 := by
    refine List.forall_mem_cons.mpr ⟨⟨3693,3617,2712,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=478) (u:=2764) (l:=[2786434]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok53r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
namespace Micic
theorem ok53r3 : panelOK 2765 2765 2765 478 1556962 1228800 (oddMask 23) [1614802, 1616958, 1621972, 1623952, 1624240, 1655392, 1733482, 1743618, 1794808, 1803022, 1803568, 1972762, 2049022, 2162248, 2178768, 2226238, 2324682, 2367862, 2422972, 2446030, 2454532, 2564038, 2583262, 2628448, 2642278, 2685130, 2712742, 2753908, 2762122] = true := by decide +kernel
theorem cover53r3 (k : ℕ) (p : 29163520 < k) (q : k ≤ 34078720) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 4352 := by
  let t := (k-22935675)/4
  have eq : k = 4*t + 2765^2 + 2765^2 + 2765^2 := by
    change k = 4*t + 7645225 + 7645225 + 7645225
    unfold t
    omega
  have valid : ∀ j ∈ ([1614802, 1616958, 1621972, 1623952, 1624240, 1655392, 1733482, 1743618, 1794808, 1803022, 1803568, 1972762, 2049022, 2162248, 2178768, 2226238, 2324682, 2367862, 2422972, 2446030, 2454532, 2564038, 2583262, 2628448, 2642278, 2685130, 2712742, 2753908, 2762122] : List ℕ), covered (4*j + 2765^2 + 2765^2 + 2765^2) 4352 := by
    refine List.forall_mem_cons.mpr ⟨⟨3385,3333,2613,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨3449,3359,2495,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨3433,3393,2475,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨3345,3307,2703,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨3335,3327,2691,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨3381,3291,2701,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨3411,3411,2569,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨3401,3395,2611,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨3417,3317,2727,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨3369,3369,2729,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨3565,3291,2571,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨3549,3409,2571,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨3585,3407,2583,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨3751,3045,2871,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨3569,3569,2485,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨3603,3567,2477,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨3535,3487,2753,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨3683,3615,2403,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨3677,3603,2475,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨3591,3515,2733,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨3633,3467,2745,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨3675,3489,2741,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨3631,3561,2721,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨3711,3661,2505,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨3689,3645,2571,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨3733,3291,2985,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨3669,3661,2631,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨3657,3643,2703,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨3711,3609,2681,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=478) (u:=2764) (l:=[1614802, 1616958, 1621972, 1623952, 1624240, 1655392, 1733482, 1743618, 1794808, 1803022, 1803568, 1972762, 2049022, 2162248, 2178768, 2226238, 2324682, 2367862, 2422972, 2446030, 2454532, 2564038, 2583262, 2628448, 2642278, 2685130, 2712742, 2753908, 2762122]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok53r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
namespace Micic
theorem win29163520 : region 29163520 34078720 := by
  intro k p q h s
  refine ⟨(29163520,4352),by decide +kernel,by decide,p,?_⟩
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · exact cover53r1 k p q r
  · exact cover53r2 k p q r
  · exact cover53r3 k p q r s
theorem block53 : region 445 34078720 := concat block52 win29163520
end Micic
