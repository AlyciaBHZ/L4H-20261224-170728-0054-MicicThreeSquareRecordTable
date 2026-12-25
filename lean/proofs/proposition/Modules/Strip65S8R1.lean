import Panels
namespace Micic
theorem ok65S8r1 : panelOK 15409 15408 15408 1171 25126696 6000000 0 [28129557, 30144942, 30242646] = true := by decide +kernel
theorem cover65S8r1 (k : ℕ) (p : 812756992 < k) (q : k ≤ 836756992) (r : k%4 = 1)  : covered k 24576 := by
  let t := (k-712250209)/4
  have eq : k = 4*t + 15409^2 + 15408^2 + 15408^2 := by
    change k = 4*t + 237437281 + 237406464 + 237406464
    unfold t
    omega
  have valid : ∀ j ∈ ([28129557, 30144942, 30242646] : List ℕ), covered (4*j + 15409^2 + 15408^2 + 15408^2) 24576 := by
    refine List.forall_mem_cons.mpr ⟨⟨17241,17160,15266,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17576,17565,14676,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17274,17254,15399,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1171) (u:=15408) (l:=[28129557, 30144942, 30242646]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok65S8r1) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
