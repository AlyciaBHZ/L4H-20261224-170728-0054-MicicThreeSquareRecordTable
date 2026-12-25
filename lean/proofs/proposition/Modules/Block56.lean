import Block55
import Strip56R1
import Strip56R2
import Strip56R3
namespace Micic
theorem win60817408 : region 60817408 67108864 := by
  intro k p q h s
  refine ⟨(60817408,7168),by decide +kernel,by decide,p,?_⟩
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · exact cover56r1 k p q r
  · exact cover56r2 k p q r
  · exact cover56r3 k p q r s
theorem block56 : region 445 67108864 := concat block55 win60817408
end Micic
