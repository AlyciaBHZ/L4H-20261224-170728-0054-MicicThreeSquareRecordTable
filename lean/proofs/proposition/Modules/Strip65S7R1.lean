import Panels
namespace Micic
theorem ok65S7r1 : panelOK 15165 15164 15164 1173 24721494 6000000 0 [26939069, 29456744] = true := by decide +kernel
theorem cover65S7r1 (k : ℕ) (p : 788756992 < k) (q : k ≤ 812756992) (r : k%4 = 1)  : covered k 24576 := by
  let t := (k-689871017)/4
  have eq : k = 4*t + 15165^2 + 15164^2 + 15164^2 := by
    change k = 4*t + 229977225 + 229946896 + 229946896
    unfold t
    omega
  have valid : ∀ j ∈ ([26939069, 29456744] : List ℕ), covered (4*j + 15165^2 + 15164^2 + 15164^2) 24576 := by
    refine List.forall_mem_cons.mpr ⟨⟨17076,16854,14899,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨17196,16909,15036,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1173) (u:=15164) (l:=[26939069, 29456744]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok65S7r1) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
