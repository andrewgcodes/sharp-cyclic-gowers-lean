import SharpCoordModeRegular
import SharpGowersTwistCube
import SharpShortCharacters

/-! The exact phase in the vertical Fourier automorphy formula. We use
positive characters and conjugate them in the Fourier coefficients. -/
noncomputable section
namespace Cyclic.Sharp.Vertical
open MeasureTheory UnitAddTorus Coord
open scoped ComplexConjugate Matrix
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

lemma pairing_add {k : ℕ} (l n : Z k) (x : Vec k) :
    pairing (l+n) x = pairing l x + pairing n x := Twist.dot_sum l n x

lemma mFourier_torus {k : ℕ} (l : Z k) (x : Vec k) :
    mFourier l (Ext.torus x) = Gowers.e (pairing l x) := Twist.mFourier_dot _ _

lemma mFourier_rep {k : ℕ} (l : Z k) (x : Torus k) :
    mFourier l x = Gowers.e (pairing l (Ext.rep x)) := by
  rw [← mFourier_torus,Ext.torus_rep]

lemma mFourier_unit {k : ℕ} (l : Z k) (x : Torus k) : ‖mFourier l x‖ = 1 := by
  rw [mFourier_rep,Twist.phase_norm]

lemma coeff_translate {k : ℕ} (f : Torus k → ℂ) (l : Z k) (u : Torus k) :
    mFourierCoeff (fun x => f (u+x)) l = mFourier l u * mFourierCoeff f l := by
  rw [coeff_integral,coeff_integral,← integral_add_left_eq_self (μ := haar k)
    (fun x => mFourier (-l) x * f x) u,← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  simp only [mFourier_neg,torus_char_add,map_mul]
  have hc := Twist.unit_cancel (mFourier_unit l u)
  linear_combination -conj (mFourier l x) * f (u+x) * hc

def drift (a : Horiz G) (n : Z (count G 1)) (x : Torus (count G 2)) :=
  w₃ G a (realZ n) + D G (realZ n) (w₂ G a (realZ n)+Ext.rep x)

lemma Q_shift (a : Horiz G) (n : Z (count G 1)) (x : Torus (count G 2))
    (z : Torus (count G 3)) :
    Q G (a+realZ n) x z =
      Q G a (Ext.torus (w₂ G a (realZ n))+x) (Ext.torus (drift G a n x)+z) := by
  have h := Q_torus G a (w₂ G a (realZ n)+Ext.rep x) (drift G a n x+Ext.rep z)
  rw [Ext.torus_add,Ext.torus_add,Ext.torus_rep,Ext.torus_rep] at h
  rw [h,Q,project_translate G _ _ _ _ (integral_realZ n),drift]
  rw [add_right_comm (w₃ _ _ _)]

variable (f : G.Space → ℂ)

theorem topMode_shift (a : Horiz G) (χ : Z (count G 3)) (n : Z (count G 1))
    (x : Torus (count G 2)) :
    topMode G f (a+realZ n) χ x =
      Gowers.e (pairing χ (w₃ G a (realZ n)) +
        pairing (M G χ *ᵥ n) (w₂ G a (realZ n)+Ext.rep x)) *
        topMode G f a χ (Ext.torus (w₂ G a (realZ n)) + x) := by
  have h := coeff_translate
    (fun z => f (Q G a (Ext.torus (w₂ G a (realZ n))+x) z)) χ (Ext.torus (drift G a n x))
  rw [mFourier_torus,drift,map_add,← M_pair] at h
  simpa only [topMode,Q_shift,drift] using h

lemma topMode_shift_norm (a : Horiz G) (χ : Z (count G 3)) (n : Z (count G 1))
    (x : Torus (count G 2)) :
    ‖topMode G f (a+realZ n) χ x‖ =
      ‖topMode G f a χ (Ext.torus (w₂ G a (realZ n)) + x)‖ := by
  rw [topMode_shift,norm_mul,Twist.phase_norm,one_mul]

theorem mode_shift (a : Horiz G) (l : Z (count G 2)) (χ : Z (count G 3))
    (n : Z (count G 1)) :
    mode G f (a+realZ n) (l + M G χ *ᵥ n) χ =
      Gowers.e (modePhase G χ n (a,l)) * mode G f a l χ := by
  rw [mode_eq,mode_eq,← integral_add_left_eq_self (μ := haar (count G 2))
    (fun x => topMode G f a χ x * conj (mFourier l x)) (Ext.torus (w₂ G a (realZ n))),
    ← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  dsimp only
  rw [topMode_shift,torus_char_add,mFourier_torus,mFourier_rep l x,mFourier_rep (l+_) x,
    ← Twist.phase_add,← Gowers.e_neg,← Gowers.e_neg,mul_right_comm,← Twist.phase_add,
    mul_left_comm (Gowers.e _),← Twist.phase_add]
  rw [mul_comm (topMode _ _ _ _ _)]
  simp only [modePhase,map_add,pairing_add]
  ring_nf

theorem mode_norm_shift (a : Horiz G) (l : Z (count G 2)) (χ : Z (count G 3))
    (n : Z (count G 1)) :
    ‖mode G f (a+realZ n) (l + M G χ *ᵥ n) χ‖ = ‖mode G f a l χ‖ := by
  rw [mode_shift,norm_mul,Twist.phase_norm,one_mul]

theorem mode_periodic (χ : Z (count G 3)) :
    Ext.Periodic (M G χ) (fun u => ‖mode G f u.1 u.2 χ‖) :=
  fun a l n => mode_norm_shift G f a l χ n

theorem mode_norm_lift (χ : Z (count G 3)) (a : Horiz G) (l : Z (count G 2)) :
    modeNorm G f χ (Ext.lift (M G χ) (a,l)) = ‖mode G f a l χ‖ :=
  (mode_periodic G f χ).section_lift _

#print axioms Q_shift
#print axioms topMode_shift
#print axioms mode_shift
#print axioms mode_norm_lift
end Cyclic.Sharp.Vertical
