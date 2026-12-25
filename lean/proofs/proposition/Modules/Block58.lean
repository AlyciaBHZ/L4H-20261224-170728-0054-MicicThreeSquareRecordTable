import Block57
import Strip58S0R1
import Strip58S0R2
import Strip58S0R3
namespace Micic
theorem win116654080 : region 116654080 136314880 := by
  intro k p q h s
  refine ⟨(116654080,8704),by decide +kernel,by decide,by change 116654080 < k;omega,?_⟩
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · exact cover58S0r1 k p q r
  · exact cover58S0r2 k p q r
  · exact cover58S0r3 k p q r s
theorem block58 : region 445 136314880 := (concat block57 win116654080)
end Micic
