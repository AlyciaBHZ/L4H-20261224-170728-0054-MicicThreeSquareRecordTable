import Block51
import Panels
namespace Micic
theorem ok52r1 : panelOK 2013 2012 2012 728 1157190 3096576 0 [] = true := by decide +kernel
theorem cover52r1 (k : ℕ) (p : 16777216 < k) (q : k ≤ 29163520) (r : k%4 = 1)  : covered k 4096 := by
  let t := (k-12148457)/4
  have eq : k = 4*t + 2013^2 + 2012^2 + 2012^2 := by
    change k = 4*t + 4052169 + 4048144 + 4048144
    unfold t
    omega
  refine panelSound (n:=728) (u:=2012) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq (by simp) ?_
  apply panelGood (ok52r1) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
namespace Micic
theorem ok52r2 : panelOK 2013 2013 2012 728 1156184 3096576 0 [] = true := by decide +kernel
theorem cover52r2 (k : ℕ) (p : 16777216 < k) (q : k ≤ 29163520) (r : k%4 = 2)  : covered k 4096 := by
  let t := (k-12152482)/4
  have eq : k = 4*t + 2013^2 + 2013^2 + 2012^2 := by
    change k = 4*t + 4052169 + 4052169 + 4048144
    unfold t
    omega
  refine panelSound (n:=728) (u:=2012) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq (by simp) ?_
  apply panelGood (ok52r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
namespace Micic
theorem ok52r3 : panelOK 2013 2013 2013 728 1155178 3096576 (oddMask 23) [1168234] = true := by decide +kernel
theorem cover52r3 (k : ℕ) (p : 16777216 < k) (q : k ≤ 29163520) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 4096 := by
  let t := (k-12156507)/4
  have eq : k = 4*t + 2013^2 + 2013^2 + 2013^2 := by
    change k = 4*t + 4052169 + 4052169 + 4052169
    unfold t
    omega
  have valid : ∀ j ∈ ([1168234] : List ℕ), covered (4*j + 2013^2 + 2013^2 + 2013^2) 4096 := by
    refine List.forall_mem_cons.mpr ⟨⟨2555,2547,1953,by unfold micicTriple; decide,by decide⟩,?_⟩
    simp
  refine panelSound (n:=728) (u:=2012) (l:=[1168234]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok52r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
namespace Micic
theorem win16777216 : region 16777216 29163520 := by
  intro k p q h s
  refine ⟨(16777216,4096),by decide +kernel,by decide,p,?_⟩
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · exact cover52r1 k p q r
  · exact cover52r2 k p q r
  · exact cover52r3 k p q r s
theorem block52 : region 445 29163520 := concat block51 win16777216
end Micic
