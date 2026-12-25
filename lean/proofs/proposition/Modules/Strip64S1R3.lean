import Panels
namespace Micic
theorem ok64S1r3 : panelOK 12725 12725 12725 1194 20870662 6000000 (oddMask 22) [21102958, 21616662, 21960598, 22246948, 23080498] = true := by decide +kernel
theorem cover64S1r3 (k : ℕ) (p : 569259520 < k) (q : k ≤ 593259520) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 18432 := by
  let t := (k-485776875)/4
  have eq : k = 4*t + 12725^2 + 12725^2 + 12725^2 := by
    change k = 4*t + 161925625 + 161925625 + 161925625
    unfold t
    omega
  have valid : ∀ j ∈ ([21102958, 21616662, 21960598, 22246948, 23080498] : List ℕ), covered (4*j + 12725^2 + 12725^2 + 12725^2) 18432 := by
    refine List.forall_mem_cons.mpr ⟨⟨14367,14307,12613,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨14717,14255,12347,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨14469,14415,12509,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨14693,14607,12063,by unfold micicTriple; decide,by decide⟩,?_⟩
    refine List.forall_mem_cons.mpr ⟨⟨14745,14721,11999,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=1194) (u:=12724) (l:=[21102958, 21616662, 21960598, 22246948, 23080498]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok64S1r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
