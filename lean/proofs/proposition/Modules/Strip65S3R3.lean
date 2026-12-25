import Panels
namespace Micic
theorem ok65S3r3 : panelOK 14145 14145 14145 1182 23128480 6000000 (oddMask 22) [23453998, 24820942, 25296058, 25375498, 25579660, 27068338, 27175308, 27353848, 28120438] = true := by decide +kernel
theorem cover65S3r3 (k : ℕ) (p : 692756992 < k) (q : k ≤ 716756992) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 24576 := by
  let t := (k-600243075)/4
  have eq : k = 4*t + 14145^2 + 14145^2 + 14145^2 := by
    change k = 4*t + 200081025 + 200081025 + 200081025
    unfold t
    omega
  have valid : ∀ j ∈ ([23453998, 24820942, 25296058, 25375498, 25579660, 27068338, 27175308, 27353848, 28120438] : List ℕ), covered (4*j + 14145^2 + 14145^2 + 14145^2) 24576 := by
    refine List.forall_mem_cons.mpr ⟨⟨16023,15483,14057,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16151,16131,13359,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨15945,15759,14101,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16161,15825,13789,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16169,16077,13515,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16149,15865,14001,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16061,15985,13981,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16115,15909,14031,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16023,16013,14127,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1182) (u:=14144) (l:=[23453998, 24820942, 25296058, 25375498, 25579660, 27068338, 27175308, 27353848, 28120438]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok65S3r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
