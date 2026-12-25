import Panels
namespace Micic
theorem ok65S10r1 : panelOK 15889 15888 15888 1168 25859896 6000000 0 [29522382, 31674426] = true := by decide +kernel
theorem cover65S10r1 (k : ℕ) (p : 860756992 < k) (q : k ≤ 884756992) (r : k%4 = 1)  : covered k 24576 := by
  let t := (k-757317409)/4
  have eq : k = 4*t + 15889^2 + 15888^2 + 15888^2 := by
    change k = 4*t + 252460321 + 252428544 + 252428544
    unfold t
    omega
  have valid : ∀ j ∈ ([29522382, 31674426] : List ℕ), covered (4*j + 15889^2 + 15888^2 + 15888^2) 24576 := by
    refine List.forall_mem_cons.mpr ⟨⟨17913,17782,15438,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17939,17676,15804,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1168) (u:=15888) (l:=[29522382, 31674426]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok65S10r1) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
