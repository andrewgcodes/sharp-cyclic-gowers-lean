import OrdersControlTransferDefs
import OrdersCoordRealize
import ControlPeriodChar

/-! Fourier characters for the small moduli. The single coordinate
of the circle has weight one in every positive ambient step. -/
noncomputable section
namespace Cyclic.Orders.Nil.Transfer
open Gowers
open Control.Period (frequency angle phase_norm phase_step)
open scoped ComplexConjugate
set_option autoImplicit false
variable {s D N d : ℕ} {L L' : ℝ}

def circle (s : ℕ) (hs : 2 ≤ s) : Model 1 where
  step := s-1
  w _ := 1
  positive _ := le_rfl
  degree _ := by omega
  sorted := monotone_const
  mul := (· + ·)
  assoc := add_assoc
  ordered _ _ _ := rfl
  law _ := by simp only [Pi.add_apply,sub_self];exact .zero
  mul_integral := Control.Period.circle.mul_integral

lemma circle_heights (hs : 2 ≤ s) :
    (circle s hs).Rationality 1 ∧ (circle s hs).PresentationHeight 1 := by
  have he (x y : Vec 1) : (circle s hs).comm x y = 0 := by
    rw [Model.comm,show (circle s hs).mul x y = (circle s hs).mul y x from add_comm _ _,
      Model.mul_inv]
  constructor
  · intro i j k
    exact ⟨0,by simp [Model.bracket,he],by decide,by decide⟩
  intro i j k
  simp [he]

lemma angle_bound (hs : 2 ≤ s) : (circle s hs).Decoder 1 8 angle := by
  apply (circle s hs).decoder_of_steps (F := angle) (by norm_num) (fun x => (phase_norm _).le)
    Control.Period.angle_decoder.invariant
  intro b x
  have he : angle ((circle s hs).mul b x) = Gowers.e (b 0) * angle x := by
    change Gowers.e (b 0 + x 0) = Gowers.e (b 0) * Gowers.e (x 0)
    rw [Gowers.e,Gowers.e,Gowers.e,Complex.ofReal_add,mul_add,Complex.exp_add]
  rw [he,← sub_one_mul,norm_mul,angle,phase_norm,mul_one]
  exact (phase_step _).trans (by
    rw [show (2:ℝ)^3 = 8 by norm_num]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (by norm_num))

lemma weaken {G : Model d} {F : Vec d → ℂ} (h : G.Decoder 1 L F) (hle : L ≤ L') :
    G.Decoder 1 L' F :=
  ⟨h.1,fun x y => (h.2 x y).trans (mul_le_mul_of_nonneg_right hle (G.dist_nonneg _ _))⟩

variable [NeZero N]

omit [NeZero N] in
lemma freq_pow (hs : 2 ≤ s) (a : ZMod N) (n : ℕ) :
    (circle s hs).pow (frequency a) n = Control.Period.circle.pow (frequency a) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Model.pow_succ,ih,Coord.Model.pow_succ]
    rfl

lemma character (hs : 2 ≤ s) (hD : 1 ≤ D) (hL : 8 ≤ L) (a : ZMod N) :
    Periodic s D L (chi a) := by
  obtain ⟨hr,hp⟩ := circle_heights hs
  refine ⟨1,hD,_,rfl,hr,hp,frequency (-a),?_,angle,weaken (angle_bound hs) hL,fun x => ?_⟩
  · rw [Model.Linear,freq_pow]
    exact Control.Period.frequency_linear _
  rw [Model.orbit,freq_pow]
  change conj (angle (Control.Period.circle.orbit (frequency (-a)) x)) = _
  rw [Control.Period.angle_chi,chi_neg_left,starRingEnd_self_apply]

#print axioms character
end Cyclic.Orders.Nil.Transfer
