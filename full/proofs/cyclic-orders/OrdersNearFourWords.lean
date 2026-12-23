import OrdersNearFourCycle
import OrdersUnitsNearFourRead

/-! All interval slopes are chosen before the quadruple. The
quadruple error shrinks in inverse proportion to the length. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Slope
open Denom.Exact (IBox)
set_option autoImplicit false

theorem interval : Interval := by
  intro r m n H _ U W R hR hw M hM S h h0 hadd
  have ha (a : H) (i : Fin m) : ∃ v : Y r, S a → ∀ j, j ≤ M i →
      Small U W (2*(2:ℝ)^n) ((h a i j,0) - j • v) := by
    by_cases hs : S a
    · obtain ⟨v,hv⟩ := linear_interval (hM i) (h a i) (h0 a hs i) (hadd a hs i) hw hR
      exact ⟨v,fun _ => hv⟩
    exact ⟨0,fun hh => (hs hh).elim⟩
  choose F hF using ha
  refine ⟨F,fun a ha i => hF a i ha,?_⟩
  intro q hq he i
  apply divided (hM i) hw (by linarith [show 0 ≤ (2:ℝ)^n by positivity])
  intro j hj
  obtain ⟨ha,hb,hc,hd⟩ := hq
  have h1 := ((hF q.1 i ha j hj).add (hF q.2.1 i hb j hj)).sub (hF q.2.2 i hc j hj)
  have h2 := h1.sub (hF (q.1+q.2.1-q.2.2) i hd j hj)
  have heq : (alt4 h q i j,(0:Vec r)) =
      ((h q.1 i j,0) : Y r) + (h q.2.1 i j,0) -
        (h q.2.2 i j,0) - (h (q.1+q.2.1-q.2.2) i j,0) := by
    ext <;> simp [alt4]
  have hh := (Small.of_box W (he i j hj)).sub h2
  rw [heq] at hh
  convert hh using 1
  · ring
  · simp only [alt4,Pi.sub_apply,Pi.add_apply,smul_sub,smul_add]
    abel

theorem words (hm : MetricLift) : Words := words_of_interval hm interval

#print axioms interval
#print axioms words
end Cyclic.Orders.NearFour.Slope
end
