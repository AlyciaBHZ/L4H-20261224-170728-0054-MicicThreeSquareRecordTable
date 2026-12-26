import Block53
import Strip54R1
import Strip54R2
import Strip54R3
namespace Micic
theorem win34078720 : region 34078720 38797312 := by
  intro k p q h s
  refine ⟨(34078720,4608),by decide +kernel,by decide,p,?_⟩
  rcases (show k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with r|r|r
  · exact cover54r1 k p q r
  · exact cover54r2 k p q r
  · exact cover54r3 k p q r s
theorem block54 : region 445 38797312 := concat block53 win34078720
end Micic
