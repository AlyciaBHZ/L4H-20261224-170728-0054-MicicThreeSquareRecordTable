import Panels
namespace Micic
theorem ok65S2r1 : panelOK 13881 13880 13880 1183 22691508 6000000 0 [28047628] = true := by decide +kernel
theorem cover65S2r1 (k : ℕ) (p : 668756992 < k) (q : k ≤ 692756992) (r : k%4 = 1)  : covered k 24576 := by
  let t := (k-577990961)/4
  have eq : k = 4*t + 13881^2 + 13880^2 + 13880^2 := by
    change k = 4*t + 192682161 + 192654400 + 192654400
    unfold t
    omega
  have valid : ∀ j ∈ ([28047628] : List ℕ), covered (4*j + 13881^2 + 13880^2 + 13880^2) 24576 := by
    refine List.forall_mem_cons.mpr ⟨⟨15968,15832,13585,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1183) (u:=13880) (l:=[28047628]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok65S2r1) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
