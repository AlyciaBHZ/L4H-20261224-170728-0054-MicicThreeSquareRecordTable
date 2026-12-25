import Panels
namespace Micic
theorem ok65S4r2 : panelOK 14405 14405 14404 1180 23568432 6000000 0 [26663338] = true := by decide +kernel
theorem cover65S4r2 (k : ℕ) (p : 716756992 < k) (q : k ≤ 740756992) (r : k%4 = 2)  : covered k 24576 := by
  let t := (k-622483266)/4
  have eq : k = 4*t + 14405^2 + 14405^2 + 14404^2 := by
    change k = 4*t + 207504025 + 207504025 + 207475216
    unfold t
    omega
  have valid : ∀ j ∈ ([26663338] : List ℕ), covered (4*j + 14405^2 + 14405^2 + 14404^2) 24576 := by
    refine List.forall_mem_cons.mpr ⟨⟨16439,16056,14181,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1180) (u:=14404) (l:=[26663338]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok65S4r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
