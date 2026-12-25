import Panels
namespace Micic
theorem ok65S10r2 : panelOK 15889 15889 15888 1168 25851952 6000000 0 [30043418, 30212093, 31831838] = true := by decide +kernel
theorem cover65S10r2 (k : ℕ) (p : 860756992 < k) (q : k ≤ 884756992) (r : k%4 = 2)  : covered k 24576 := by
  let t := (k-757349186)/4
  have eq : k = 4*t + 15889^2 + 15889^2 + 15888^2 := by
    change k = 4*t + 252460321 + 252460321 + 252428544
    unfold t
    omega
  have valid : ∀ j ∈ ([30043418, 30212093, 31831838] : List ℕ), covered (4*j + 15889^2 + 15889^2 + 15888^2) 24576 := by
    refine List.forall_mem_cons.mpr ⟨⟨17887,17883,15420,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17795,17622,15843,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17907,17760,15767,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1168) (u:=15888) (l:=[30043418, 30212093, 31831838]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok65S10r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
