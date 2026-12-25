import Block56
import Strip57R1
import Strip57R2
import Strip57R3
namespace Micic
theorem win67108864 : region 67108864 116654080 := by
  intro k p q h s
  refine ⟨(67108864,8192),by decide +kernel,by decide,p,?_⟩
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · exact cover57r1 k p q r
  · exact cover57r2 k p q r
  · exact cover57r3 k p q r s
theorem block57 : region 445 116654080 := concat block56 win67108864
end Micic
