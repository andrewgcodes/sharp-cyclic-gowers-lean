import U3ControlChart
import U3CoordProduct

/-! A global decoder on the doubled product. The minimum cutoff is
unchanged on the orbit. Its cost and the correction cost are independent
of the dimension and of the original, potentially unbounded, speeds. -/
noncomputable section
namespace Cyclic.U3.Period
open Coord Control.Period
set_option autoImplicit false
variable {d : ℕ} {B L : ℝ} {F : H d → ℂ} {ρ : ℝ → ℝ}

lemma observe_step (hF : H.Decoder 1 L F) (hL : 0 ≤ L) (hρ : Window B ρ)
    (q : Fin d → Correction) (a b : H d) (x y : H (d+1))
    {η : ℝ} (hb : ‖b‖ ≤ η) (hy : ‖y‖ ≤ η) :
    ‖observe F ρ q (b*a) (y*x) - observe F ρ q a x‖ ≤ (B + L*9)*η := by
  have hs : ‖(y*x).s - x.s‖ ≤ η := by
    rw [H.mul_s,add_sub_cancel_right]
    exact y.norm_s.trans hy
  by_cases he : ∀ i, ⌊(y*x).s i⌋ = ⌊x.s i⌋
  · have hg := (hρ.gate_diff _ _ he).trans (mul_le_mul_of_nonneg_left hs hρ.pos)
    have hc := correction_step q x y b hy hb he
    have hf := (hF.step hL _ (correction q x * a)).trans (mul_le_mul_of_nonneg_left hc hL)
    rw [mul_assoc,inv_mul_cancel_left,mul_assoc,← mul_assoc L] at hf
    rw [add_mul]
    exact (weighted_diff (hF.1 _) (hρ.gate_size _)).trans (add_le_add hg hf)
  push Not at he
  obtain ⟨i,hi⟩ := he
  have hw := (hρ.gate_seam _ _ hi).trans (mul_le_mul_of_nonneg_left hs hρ.pos)
  have hη := b.nonneg.trans hb
  rw [add_mul]
  exact (norm_sub_le_of_le (observe_bound hF _ _ _ _) (observe_bound hF _ _ _ _)).trans
    (hw.trans (le_add_of_nonneg_right (by positivity)))

def decode (F : H d → ℂ) (ρ : ℝ → ℝ) (q : Fin d → Correction) (w : H (d+(d+1))) :=
  observe F ρ q (H.left w) (H.right w)

lemma decode_decoder (hF : H.Decoder 1 L F) (hL : 0 ≤ L) (hρ : Window B ρ)
    (q : Fin d → Correction) : H.Decoder 1 (B+L*9) (decode F ρ q) := by
  have hB := hρ.pos
  apply H.decoder_of_steps (by positivity)
  · exact fun x => (observe_bound hF ρ q (H.left x) (H.right x)).trans (hρ.gate_size _)
  · intro x y hy
    rw [decode,decode,H.left_mul,H.right_mul]
    exact observe_right hF.invariant ρ q (H.left x) (H.left y) (H.right x) (H.right y)
      hy.left hy.right
  intro b x
  rw [decode,decode,H.left_mul,H.right_mul]
  exact observe_step hF hL hρ q (H.left x) (H.left b) (H.right x) (H.right b)
    b.norm_left b.norm_right

#print axioms observe_step
#print axioms decode_decoder
end Cyclic.U3.Period
