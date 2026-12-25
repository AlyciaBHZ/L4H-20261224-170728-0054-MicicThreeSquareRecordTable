import Block59
import Strip60S0R1
import Strip60S0R2
import Strip60S0R3
import Strip60S1R1
import Strip60S1R2
import Strip60S1R3
import Strip60S2R1
import Strip60S2R2
import Strip60S2R3
import Strip60S3R1
import Strip60S3R2
import Strip60S3R3
namespace Micic
theorem win155189248 : region 155189248 179189248 := by
  intro k p q h s
  refine ⟨(155189248,12288),by decide +kernel,by decide,by change 155189248 < k;omega,?_⟩
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · exact cover60S0r1 k p q r
  · exact cover60S0r2 k p q r
  · exact cover60S0r3 k p q r s
theorem win179189248 : region 179189248 203189248 := by
  intro k p q h s
  refine ⟨(155189248,12288),by decide +kernel,by decide,by change 155189248 < k;omega,?_⟩
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · exact cover60S1r1 k p q r
  · exact cover60S1r2 k p q r
  · exact cover60S1r3 k p q r s
theorem win203189248 : region 203189248 227189248 := by
  intro k p q h s
  refine ⟨(155189248,12288),by decide +kernel,by decide,by change 155189248 < k;omega,?_⟩
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · exact cover60S2r1 k p q r
  · exact cover60S2r2 k p q r
  · exact cover60S2r3 k p q r s
theorem win227189248 : region 227189248 243269632 := by
  intro k p q h s
  refine ⟨(155189248,12288),by decide +kernel,by decide,by change 155189248 < k;omega,?_⟩
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · exact cover60S3r1 k p q r
  · exact cover60S3r2 k p q r
  · exact cover60S3r3 k p q r s
theorem block60 : region 445 243269632 := (concat (concat (concat (concat block59 win155189248) win179189248) win203189248) win227189248)
end Micic
