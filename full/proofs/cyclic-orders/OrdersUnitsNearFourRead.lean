import OrdersUnitsNearFourReadSmall
import OrdersUnitsNearFourReadBridge

/-! From the interval slopes to the simultaneous bi-affine readout.
The first error pays for one interval value per axis. The second
has radius inversely proportional to the full axis length. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Slope
open Finset
set_option autoImplicit false

namespace WordRead

theorem assemble : Assembly := by
  intro r m n D U W M hM l hl X q hX H A C hq hI hF
  have hrow (i : Fin m) : Small U W ((D:ℝ)*(2*(2:ℝ)^n)+X)
      (D • ((l i).sign • ((H i,0)-(l i).natAbs • A i)) + l i • (D • A i - C i)) := by
    apply Small.add
    · apply Small.nsmul
      exact ((hI i).zsmul (l i).sign).mono
        (mul_le_of_le_one_left (by positivity) (sign_le _))
    exact ((hF i).zsmul (l i)).mono (amount (hM i) _ (hl i) hX)
  have h := ((Small.of_box W hq).nsmul D).add
    (Small.sum (R := fun _ => (D:ℝ)*(2*(2:ℝ)^n)+X) hrow)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,radius] using h

end WordRead

theorem words_of_interval (hm : MetricLift) (hs : Interval) : Words :=
  WordRead.bridge hm hs WordRead.assemble

#print axioms WordRead.assemble
#print axioms words_of_interval
end Cyclic.Orders.NearFour.Slope
end
