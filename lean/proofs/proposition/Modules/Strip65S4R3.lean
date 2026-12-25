import Panels
namespace Micic
theorem ok65S4r3 : panelOK 14405 14405 14405 1180 23561230 6000000 (oddMask 22) [23965492, 24270562, 24346552, 24390102, 25352848, 25383802, 25959988, 26345722, 27196858, 27208738, 27338518, 27721198, 28098178, 28117840, 28270468, 29067922, 29087560, 29153098, 29244288, 29473102] = true := by decide +kernel
theorem cover65S4r3 (k : ℕ) (p : 716756992 < k) (q : k ≤ 740756992) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 24576 := by
  let t := (k-622512075)/4
  have eq : k = 4*t + 14405^2 + 14405^2 + 14405^2 := by
    change k = 4*t + 207504025 + 207504025 + 207504025
    unfold t
    omega
  have valid : ∀ j ∈ ([23965492, 24270562, 24346552, 24390102, 25352848, 25383802, 25959988, 26345722, 27196858, 27208738, 27338518, 27721198, 28098178, 28117840, 28270468, 29067922, 29087560, 29153098, 29244288, 29473102] : List ℕ), covered (4*j + 14405^2 + 14405^2 + 14405^2) 24576 := by
    refine List.forall_mem_cons.mpr ⟨⟨16179,16029,14131,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16197,16105,14067,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16257,16203,13895,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16279,16241,13831,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16413,16257,13793,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16335,15873,14327,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16583,16047,13923,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16275,16147,14223,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16293,16137,14333,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16331,16155,14271,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16329,16095,14359,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16349,16179,14295,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16437,16387,14007,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16401,16305,14147,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16565,16101,14211,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16383,16293,14315,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16473,16169,14355,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16461,16335,14189,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16543,16163,14303,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨16539,16311,14171,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1180) (u:=14404) (l:=[23965492, 24270562, 24346552, 24390102, 25352848, 25383802, 25959988, 26345722, 27196858, 27208738, 27338518, 27721198, 28098178, 28117840, 28270468, 29067922, 29087560, 29153098, 29244288, 29473102]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok65S4r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
