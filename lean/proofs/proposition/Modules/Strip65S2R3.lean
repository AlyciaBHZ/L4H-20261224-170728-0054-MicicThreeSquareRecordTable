import Panels
namespace Micic
theorem ok65S2r3 : panelOK 13881 13881 13881 1183 22677628 6000000 (oddMask 22) [23071900, 24065176, 24627280, 25287256, 25782928, 25924396, 26095096, 26100466, 26178790, 26846596, 27087760, 27350770, 27978580, 28272910] = true := by decide +kernel
theorem cover65S2r3 (k : ℕ) (p : 668756992 < k) (q : k ≤ 692756992) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 24576 := by
  let t := (k-578046483)/4
  have eq : k = 4*t + 13881^2 + 13881^2 + 13881^2 := by
    change k = 4*t + 192682161 + 192682161 + 192682161
    unfold t
    omega
  have valid : ∀ j ∈ ([23071900, 24065176, 24627280, 25287256, 25782928, 25924396, 26095096, 26100466, 26178790, 26846596, 27087760, 27350770, 27978580, 28272910] : List ℕ), covered (4*j + 13881^2 + 13881^2 + 13881^2) 24576 := by
    refine List.forall_mem_cons.mpr ⟨⟨15855,15237,13667,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨15909,15141,13855,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨15861,15701,13359,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨15721,15525,13821,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨15771,15623,13725,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨15953,15603,13557,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨15891,15681,13565,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16091,16071,12855,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨15975,15333,13873,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨15775,15681,13809,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨15775,15717,13803,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨15801,15789,13729,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨15851,15801,13749,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16251,16071,12991,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1183) (u:=13880) (l:=[23071900, 24065176, 24627280, 25287256, 25782928, 25924396, 26095096, 26100466, 26178790, 26846596, 27087760, 27350770, 27978580, 28272910]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok65S2r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
