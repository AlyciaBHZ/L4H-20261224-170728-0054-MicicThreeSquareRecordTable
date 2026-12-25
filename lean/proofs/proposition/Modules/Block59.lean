import Block58
import Strip59S0R1
import Strip59S0R2
import Strip59S0R3
namespace Micic
theorem win136314880 : region 136314880 155189248 := by
  intro k p q h s
  refine ⟨(136314880,9216),by decide +kernel,by decide,by change 136314880 < k;omega,?_⟩
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · exact cover59S0r1 k p q r
  · exact cover59S0r2 k p q r
  · exact cover59S0r3 k p q r s
theorem block59 : region 445 155189248 := (concat block58 win136314880)
end Micic
