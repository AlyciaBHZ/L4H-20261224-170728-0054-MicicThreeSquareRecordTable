import Block54
import Strip55R1
import Strip55R2
import Strip55R3
namespace Micic
theorem win38797312 : region 38797312 60817408 := by
  intro k p q h s
  refine ⟨(38797312,6144),by decide +kernel,by decide,p,?_⟩
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · exact cover55r1 k p q r
  · exact cover55r2 k p q r
  · exact cover55r3 k p q r s
theorem block55 : region 445 60817408 := concat block54 win38797312
end Micic
