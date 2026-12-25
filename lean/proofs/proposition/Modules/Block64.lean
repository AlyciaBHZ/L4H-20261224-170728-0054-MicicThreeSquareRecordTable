import Block63
import Strip64S0R1
import Strip64S0R2
import Strip64S0R3
import Strip64S1R1
import Strip64S1R2
import Strip64S1R3
import Strip64S2R1
import Strip64S2R2
import Strip64S2R3
import Strip64S3R1
import Strip64S3R2
import Strip64S3R3
namespace Micic
theorem win545259520 : region 545259520 569259520 := by
  intro k p q h s
  refine ⟨(545259520,18432),by decide +kernel,by decide,by change 545259520 < k;omega,?_⟩
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · exact cover64S0r1 k p q r
  · exact cover64S0r2 k p q r
  · exact cover64S0r3 k p q r s
theorem win569259520 : region 569259520 593259520 := by
  intro k p q h s
  refine ⟨(545259520,18432),by decide +kernel,by decide,by change 545259520 < k;omega,?_⟩
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · exact cover64S1r1 k p q r
  · exact cover64S1r2 k p q r
  · exact cover64S1r3 k p q r s
theorem win593259520 : region 593259520 617259520 := by
  intro k p q h s
  refine ⟨(545259520,18432),by decide +kernel,by decide,by change 545259520 < k;omega,?_⟩
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · exact cover64S2r1 k p q r
  · exact cover64S2r2 k p q r
  · exact cover64S2r3 k p q r s
theorem win617259520 : region 617259520 620756992 := by
  intro k p q h s
  refine ⟨(545259520,18432),by decide +kernel,by decide,by change 545259520 < k;omega,?_⟩
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · exact cover64S3r1 k p q r
  · exact cover64S3r2 k p q r
  · exact cover64S3r3 k p q r s
theorem block64 : region 445 620756992 := (concat (concat (concat (concat block63 win545259520) win569259520) win593259520) win617259520)
end Micic
