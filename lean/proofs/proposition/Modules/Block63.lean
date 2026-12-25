import Block62
import Strip63S0R1
import Strip63S0R2
import Strip63S0R3
import Strip63S1R1
import Strip63S1R2
import Strip63S1R3
import Strip63S2R1
import Strip63S2R2
import Strip63S2R3
import Strip63S3R1
import Strip63S3R2
import Strip63S3R3
namespace Micic
theorem win466616320 : region 466616320 490616320 := by
  intro k p q h s
  refine ⟨(466616320,17408),by decide +kernel,by decide,by change 466616320 < k;omega,?_⟩
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · exact cover63S0r1 k p q r
  · exact cover63S0r2 k p q r
  · exact cover63S0r3 k p q r s
theorem win490616320 : region 490616320 514616320 := by
  intro k p q h s
  refine ⟨(466616320,17408),by decide +kernel,by decide,by change 466616320 < k;omega,?_⟩
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · exact cover63S1r1 k p q r
  · exact cover63S1r2 k p q r
  · exact cover63S1r3 k p q r s
theorem win514616320 : region 514616320 538616320 := by
  intro k p q h s
  refine ⟨(466616320,17408),by decide +kernel,by decide,by change 466616320 < k;omega,?_⟩
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · exact cover63S2r1 k p q r
  · exact cover63S2r2 k p q r
  · exact cover63S2r3 k p q r s
theorem win538616320 : region 538616320 545259520 := by
  intro k p q h s
  refine ⟨(466616320,17408),by decide +kernel,by decide,by change 466616320 < k;omega,?_⟩
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · exact cover63S3r1 k p q r
  · exact cover63S3r2 k p q r
  · exact cover63S3r3 k p q r s
theorem block63 : region 445 545259520 := (concat (concat (concat (concat block62 win466616320) win490616320) win514616320) win538616320)
end Micic
