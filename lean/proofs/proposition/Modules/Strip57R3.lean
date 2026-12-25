import Panels
namespace Micic
theorem ok57r3 : panelOK 4129 4129 4129 1354 3990736 12386304 (oddMask 23) [16308250] = true := by decide +kernel
theorem cover57r3 (k : ℕ) (p : 67108864 < k) (q : k ≤ 116654080) (r : k%4 = 3) (h : k%8 ≠ 7) : covered k 8192 := by
  let t := (k-51145923)/4
  have eq : k = 4*t + 4129^2 + 4129^2 + 4129^2 := by
    change k = 4*t + 17048641 + 17048641 + 17048641
    unfold t
    omega
  refine panelSound (n:=1354) (u:=4128) (l:=[16308250]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq (by intro i hi; simp at hi; subst i; exact ⟨6855,5933,5847,by unfold micicTriple; decide,by decide⟩) ?_
  apply panelGood (ok57r3) (by unfold t;omega) (by unfold t;omega)
  apply onlyOdd; unfold t; omega
end Micic
