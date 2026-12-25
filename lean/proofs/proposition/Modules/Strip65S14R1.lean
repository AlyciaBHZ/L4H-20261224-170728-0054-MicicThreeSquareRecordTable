import Panels
namespace Micic
theorem ok65S14r1 : panelOK 16809 16808 16808 1126 27299196 4080384 0 [27342017, 27747806, 28298402, 28991642, 30048317, 30575201, 30974341, 31091456] = true := by decide +kernel
theorem cover65S14r1 (k : ℕ) (p : 956756992 < k) (q : k ≤ 973078528) (r : k%4 = 1)  : covered k 24576 := by
  let t := (k-847560209)/4
  have eq : k = 4*t + 16809^2 + 16808^2 + 16808^2 := by
    change k = 4*t + 282542481 + 282508864 + 282508864
    unfold t
    omega
  have valid : ∀ j ∈ ([27342017, 27747806, 28298402, 28991642, 30048317, 30575201, 30974341, 31091456] : List ℕ), covered (4*j + 16809^2 + 16808^2 + 16808^2) 24576 := by
    refine List.forall_mem_cons.mpr ⟨⟨18530,18456,16521,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18589,18384,16584,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18766,18345,16494,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18618,18562,16503,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18575,18474,16776,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18657,18510,16708,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18751,18496,16666,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨18830,18738,16317,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1126) (u:=16808) (l:=[27342017, 27747806, 28298402, 28991642, 30048317, 30575201, 30974341, 31091456]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok65S14r1) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
