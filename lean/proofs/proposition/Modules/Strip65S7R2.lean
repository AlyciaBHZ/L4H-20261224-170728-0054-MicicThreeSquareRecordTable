import Panels
namespace Micic
theorem ok65S7r2 : panelOK 15165 15165 15164 1173 24713912 6000000 0 [29326578] = true := by decide +kernel
theorem cover65S7r2 (k : ℕ) (p : 788756992 < k) (q : k ≤ 812756992) (r : k%4 = 2)  : covered k 24576 := by
  let t := (k-689901346)/4
  have eq : k = 4*t + 15165^2 + 15165^2 + 15164^2 := by
    change k = 4*t + 229977225 + 229977225 + 229946896
    unfold t
    omega
  have valid : ∀ j ∈ ([29326578] : List ℕ), covered (4*j + 15165^2 + 15165^2 + 15164^2) 24576 := by
    refine List.forall_mem_cons.mpr ⟨⟨17205,16888,15033,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1173) (u:=15164) (l:=[29326578]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok65S7r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
