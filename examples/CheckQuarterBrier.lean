import FormalSLT.Applications.QuarterBrier
import FormalSLT.Applications.VerifiedBrierFixed

open FormalSLT.Applications

#check QuarterBrier.endpoint_sound
#check QuarterBrier.selected_text_sound
#check QuarterBrier.blend_text_sound
#check VerifiedBrierRisk.pmf_ok
#check VerifiedBrierRisk.pool_eq
#check VerifiedBrierRisk.lift_event
#print axioms QuarterBrier.endpoint_sound
#print axioms QuarterBrier.selected_text_sound
#print axioms QuarterBrier.blend_text_sound
#print axioms VerifiedBrierRisk.pmf_ok
#print axioms VerifiedBrierRisk.pool_eq
#print axioms VerifiedBrierRisk.lift_event

/- Exact arithmetic controls for the published inputs. The CSV verifier independently
checks the rows and binds the protocol. These reductions fix the integer moments. -/
namespace FormalSLT.Examples.QuarterBrier

open FormalSLT.Applications.QuarterBrier FormalSLT.Applications.VerifiedBrierEndpoint

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

example : endpoint 2 4096 65535 1059845358822 2354185498983128870850 (1/20) =
    68544/1000000 := by decide +kernel

private def words : ℚ := endpoint 4 2398 10000 22067979449 1199303249691473057 (1/20)
private def cross : ℚ := endpoint 4 2398 10000 15002238269 589286942744894383 (1/20)
private def typography : ℚ := endpoint 4 2398 10000 29302296983 1480781114793141959 (1/20)
private def blend (w : ℚ) : ℚ :=
  roundUp (w^2 * words + 2*w*(1-w)*cross + (1-w)^2*typography)

-- Hold the original weights fixed, then separately optimize for the new endpoint.
example : blend (72553/112706) = 95262/1000000 := by decide +kernel
example : blend (63995/96942) = 95236/1000000 := by decide +kernel

end FormalSLT.Examples.QuarterBrier
