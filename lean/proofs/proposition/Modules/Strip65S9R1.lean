import Panels
namespace Micic
theorem ok65S9r1 : panelOK 15649 15648 15648 1170 25536496 6000000 0 [26343102, 30991701] = true := by decide +kernel
theorem cover65S9r1 (k : ℕ) (p : 836756992 < k) (q : k ≤ 860756992) (r : k%4 = 1)  : covered k 24576 := by
  let t := (k-734611009)/4
  have eq : k = 4*t + 15649^2 + 15648^2 + 15648^2 := by
    change k = 4*t + 244891201 + 244859904 + 244859904
    unfold t
    omega
  have valid : ∀ j ∈ ([26343102, 30991701] : List ℕ), covered (4*j + 15649^2 + 15648^2 + 15648^2) 24576 := by
    refine List.forall_mem_cons.mpr ⟨⟨17541,17140,15444,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17673,17600,15378,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1170) (u:=15648) (l:=[26343102, 30991701]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok65S9r1) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
