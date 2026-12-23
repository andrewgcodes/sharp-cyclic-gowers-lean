import LinkDefs
import CoordTarget
import GowersFourier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Every cyclic character in the finite Fourier convention is an exact
one-dimensional periodic test. The angular Lipschitz constant is at most 8. -/
noncomputable section
namespace Cyclic.Control.Period
open Coord
set_option autoImplicit false

def circle : Model 1 where
  w _ := 1
  positive _ := le_rfl
  degree _ := by decide
  sorted := monotone_const
  mul x y := x + y
  assoc := add_assoc
  ordered _ _ _ := rfl
  law _ := by
    simp only [Pi.add_apply,sub_self]
    exact .zero
  mul_integral := by
    intro x y hx hy i
    obtain ⟨a,ha⟩ := hx i
    obtain ⟨b,hb⟩ := hy i
    exact ⟨a+b,by simp [ha,hb]⟩

lemma circle_height (M : ℕ) : circle.PresentationHeight M := by
  intro i j k
  have he : ∀ x y, circle.mul x y = circle.mul y x := fun _ _ => add_comm _ _
  rw [Model.comm,he (axis i 1),Model.mul_inv]
  simp

def angle (x : Vec 1) := Gowers.e (x 0)

lemma phase_norm (t : ℝ) : ‖Gowers.e t‖ = 1 := by
  have he : 2 * Real.pi * Complex.I * (t:ℂ) = ↑(2*Real.pi*t) * Complex.I := by
    push_cast; ring
  rw [Gowers.e,he,Complex.norm_exp_ofReal_mul_I]

lemma phase_step (t : ℝ) : ‖Gowers.e t - 1‖ ≤ 2^3 * ‖t‖ := by
  have he : 2 * Real.pi * Complex.I * (t:ℂ) = Complex.I * ↑(2*Real.pi*t) := by
    push_cast; ring
  rw [Gowers.e,he]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [norm_mul,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 2*Real.pi)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) (norm_nonneg _)

lemma angle_decoder : circle.Decoder 1 (2^3) angle := by
  apply circle.decoder_of_steps (by norm_num) (fun x => (phase_norm _).le)
  · intro x b hb
    obtain ⟨n,hn⟩ := hb 0
    change Gowers.e (x 0 + b 0) = Gowers.e (x 0)
    rw [hn,Gowers.e,Gowers.e,Complex.ofReal_add,Complex.ofReal_intCast,mul_add,Complex.exp_add,
      mul_comm _ (n:ℂ),Complex.exp_int_mul_two_pi_mul_I,mul_one]
  intro b x
  have he : angle (circle.mul b x) = Gowers.e (b 0) * angle x := by
    change Gowers.e (b 0 + x 0) = Gowers.e (b 0) * Gowers.e (x 0)
    rw [Gowers.e,Gowers.e,Gowers.e,Complex.ofReal_add,mul_add,Complex.exp_add]
  change ‖angle (circle.mul b x) - angle x‖ ≤ _
  rw [he,← sub_one_mul,norm_mul,angle,phase_norm,mul_one]
  exact (phase_step _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (by norm_num))

variable {N : ℕ} [NeZero N]

def frequency (a : ZMod N) : Vec 1 := fun _ => a.val / (N:ℝ)

lemma frequency_pow (a : ZMod N) (n : ℕ) (i : Fin 1) :
    circle.pow (frequency a) n i = n*(a.val / (N:ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    change circle.pow (frequency a) n i + a.val / (N:ℝ) = _
    rw [ih,Nat.cast_succ,add_mul,one_mul]

lemma frequency_linear (a : ZMod N) : circle.Linear N (frequency a) := by
  intro i
  exact ⟨a.val, by rw [frequency_pow,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N)),
    Int.cast_natCast]⟩

lemma angle_chi (a x : ZMod N) : angle (circle.orbit (frequency a) x) = Gowers.chi a x := by
  rw [angle,Model.orbit,frequency_pow,Gowers.chi_val,← mul_div_assoc,mul_comm (x.val:ℝ)]

theorem chi_test (a : ZMod N) : Test 3 (Gowers.chi a) :=
  ⟨1,by decide,circle,circle_height _,_,(frequency_linear a).polynomial,
    angle,angle_decoder,angle_chi a⟩

#print axioms angle_decoder
#print axioms chi_test
end Cyclic.Control.Period
