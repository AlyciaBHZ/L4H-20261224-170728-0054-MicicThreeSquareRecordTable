import Panels
namespace Micic
theorem ok64S1r2 : panelOK 12725 12725 12724 1194 20877024 6000000 0 [] = true := by decide +kernel
theorem cover64S1r2 (k : ℕ) (p : 569259520 < k) (q : k ≤ 593259520) (r : k%4 = 2)  : covered k 18432 := by
  let t := (k-485751426)/4
  have eq : k = 4*t + 12725^2 + 12725^2 + 12724^2 := by
    change k = 4*t + 161925625 + 161925625 + 161900176
    unfold t
    omega
  have valid : ∀ j ∈ ([] : List ℕ), covered (4*j + 12725^2 + 12725^2 + 12724^2) 18432 := by
    simp
  refine panelSound (n:=1194) (u:=12724) (l:=[]) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) eq valid ?_
  apply panelGood (ok64S1r2) (by unfold t;omega) (by unfold t;omega)
  simp
end Micic
