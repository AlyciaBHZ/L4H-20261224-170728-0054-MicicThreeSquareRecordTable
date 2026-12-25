import Block61
import Strip62S0R1
import Strip62S0R2
import Strip62S0R3
import Strip62S1R1
import Strip62S1R2
import Strip62S1R3
import Strip62S2R1
import Strip62S2R2
import Strip62S2R3
import Strip62S3R1
import Strip62S3R2
import Strip62S3R3
import Strip62S4R1
import Strip62S4R2
import Strip62S4R3
import Strip62S5R1
import Strip62S5R2
import Strip62S5R3
import Strip62S6R1
import Strip62S6R2
import Strip62S6R3
import Strip62S7R1
import Strip62S7R2
import Strip62S7R3
import Strip62S8R1
import Strip62S8R2
import Strip62S8R3
namespace Micic
theorem win268435456 : region 268435456 292435456 := by
  intro k p q h s
  refine ⟨(268435456,16384),by decide +kernel,by decide,by change 268435456 < k;omega,?_⟩
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · exact cover62S0r1 k p q r
  · exact cover62S0r2 k p q r
  · exact cover62S0r3 k p q r s
theorem win292435456 : region 292435456 316435456 := by
  intro k p q h s
  refine ⟨(268435456,16384),by decide +kernel,by decide,by change 268435456 < k;omega,?_⟩
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · exact cover62S1r1 k p q r
  · exact cover62S1r2 k p q r
  · exact cover62S1r3 k p q r s
theorem win316435456 : region 316435456 340435456 := by
  intro k p q h s
  refine ⟨(268435456,16384),by decide +kernel,by decide,by change 268435456 < k;omega,?_⟩
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · exact cover62S2r1 k p q r
  · exact cover62S2r2 k p q r
  · exact cover62S2r3 k p q r s
theorem win340435456 : region 340435456 364435456 := by
  intro k p q h s
  refine ⟨(268435456,16384),by decide +kernel,by decide,by change 268435456 < k;omega,?_⟩
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · exact cover62S3r1 k p q r
  · exact cover62S3r2 k p q r
  · exact cover62S3r3 k p q r s
theorem win364435456 : region 364435456 388435456 := by
  intro k p q h s
  refine ⟨(268435456,16384),by decide +kernel,by decide,by change 268435456 < k;omega,?_⟩
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · exact cover62S4r1 k p q r
  · exact cover62S4r2 k p q r
  · exact cover62S4r3 k p q r s
theorem win388435456 : region 388435456 412435456 := by
  intro k p q h s
  refine ⟨(268435456,16384),by decide +kernel,by decide,by change 268435456 < k;omega,?_⟩
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · exact cover62S5r1 k p q r
  · exact cover62S5r2 k p q r
  · exact cover62S5r3 k p q r s
theorem win412435456 : region 412435456 436435456 := by
  intro k p q h s
  refine ⟨(268435456,16384),by decide +kernel,by decide,by change 268435456 < k;omega,?_⟩
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · exact cover62S6r1 k p q r
  · exact cover62S6r2 k p q r
  · exact cover62S6r3 k p q r s
theorem win436435456 : region 436435456 460435456 := by
  intro k p q h s
  refine ⟨(268435456,16384),by decide +kernel,by decide,by change 268435456 < k;omega,?_⟩
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · exact cover62S7r1 k p q r
  · exact cover62S7r2 k p q r
  · exact cover62S7r3 k p q r s
theorem win460435456 : region 460435456 466616320 := by
  intro k p q h s
  refine ⟨(268435456,16384),by decide +kernel,by decide,by change 268435456 < k;omega,?_⟩
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · exact cover62S8r1 k p q r
  · exact cover62S8r2 k p q r
  · exact cover62S8r3 k p q r s
theorem block62 : region 445 466616320 := (concat (concat (concat (concat (concat (concat (concat (concat (concat block61 win268435456) win292435456) win316435456) win340435456) win364435456) win388435456) win412435456) win436435456) win460435456)
end Micic
