import Block60
import Strip61S0R1
import Strip61S0R2
import Strip61S0R3
import Strip61S1R1
import Strip61S1R2
import Strip61S1R3
namespace Micic
theorem win243269632 : region 243269632 267269632 := by
  intro k p q h s
  refine ⟨(243269632,14336),by decide +kernel,by decide,by change 243269632 < k;omega,?_⟩
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · exact cover61S0r1 k p q r
  · exact cover61S0r2 k p q r
  · exact cover61S0r3 k p q r s
theorem win267269632 : region 267269632 268435456 := by
  intro k p q h s
  refine ⟨(243269632,14336),by decide +kernel,by decide,by change 243269632 < k;omega,?_⟩
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · exact cover61S1r1 k p q r
  · exact cover61S1r2 k p q r
  · exact cover61S1r3 k p q r s
theorem block61 : region 445 268435456 := (concat (concat block60 win243269632) win267269632)
end Micic
