import SharpShortDefs
import GowersExtraction
import Mathlib.Data.Matrix.Mul

/-! Twisted translations on the real cover. A simultaneous lattice
shift of the displacement and frequency costs exactly one unit phase. -/
noncomputable section
open MeasureTheory Filter UnitAddTorus Finset
open scoped BigOperators ENNReal ComplexConjugate InnerProductSpace Matrix
namespace Cyclic.Sharp.Twist
set_option autoImplicit false

abbrev IMat (d : ℕ) := Matrix (Fin d) (Fin d) ℤ
abbrev Vec (d : ℕ) := Fin d → ℝ
variable {d : ℕ} {M : IMat d} {B : Vec d → Vec d → ℝ}
variable {θ : Z d → ℂ} {f g : Vec d → ℂ}

def castZ (n : Z d) : Vec d := fun i => n i

def dot (k : Z d) (x : Vec d) := ∑ i, (k i : ℝ) * x i

def Automorphic (B : Vec d → Vec d → ℝ) (θ : Z d → ℂ) (f : Vec d → ℂ) : Prop :=
  ∀ x n, f (x+castZ n) = θ n * Gowers.e (B x (castZ n)) * f x

structure Conditions (M : IMat d) (B : Vec d → Vec d → ℝ) (θ : Z d → ℂ)
    (f : Vec d → ℂ) : Prop where
  measurable_pairing : Measurable (Function.uncurry B)
  add_left : ∀ x y z, B (x+y) z = B x z + B y z
  add_right : ∀ x y z, B x (y+z) = B x y + B x z
  matrix : ∀ n x, dot (M *ᵥ n) x = B x (castZ n) - B (castZ n) x
  norm_phase : ∀ n, ‖θ n‖ = 1
  measurable : Measurable f
  bounded : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C
  shift : Automorphic B θ f

theorem dot_add (k : Z d) (x y : Vec d) : dot k (x+y) = dot k x + dot k y := by
  simp [dot,mul_add,sum_add_distrib]

theorem dot_sum (k l : Z d) (x : Vec d) : dot (k+l) x = dot k x + dot l x := by
  simp [dot,add_mul,sum_add_distrib]

@[simp] theorem dot_zero (x : Vec d) : dot 0 x = 0 := by simp [dot]

theorem dot_cast (k n : Z d) : dot k (castZ n) = ↑(∑ i, k i * n i) := by
  simp [dot,castZ]

@[simp] theorem phase_zero : Gowers.e 0 = 1 := by simp [Gowers.e]

theorem phase_add (x y : ℝ) : Gowers.e (x+y) = Gowers.e x * Gowers.e y := by
  simp [Gowers.e,mul_add,Complex.exp_add]

@[simp] theorem phase_norm (x : ℝ) : ‖Gowers.e x‖ = 1 := by
  have h : Gowers.e x = Complex.exp (Complex.I * ((2*Real.pi*x : ℝ) : ℂ)) := by
    unfold Gowers.e
    push_cast
    congr 1
    ring
  rw [h,mul_comm,Complex.norm_exp_ofReal_mul_I]

theorem phase_int (k : ℤ) : Gowers.e k = 1 := by
  simpa only [zero_add,phase_zero] using Gowers.e_int 0 k

theorem unit_cancel {c : ℂ} (hc : ‖c‖ = 1) : conj c * c = 1 := by
  rw [Complex.conj_mul',hc,Complex.ofReal_one,one_pow]

def action (B : Vec d → Vec d → ℝ) (h : Vec d) (k : Z d) (g : Vec d → ℂ) (x : Vec d) :=
  Gowers.e (-(B h x + dot k x)) * g (x+h)

@[simp] theorem norm_action (h : Vec d) (k : Z d) (f : Vec d → ℂ) (x : Vec d) :
    ‖action B h k f x‖ = ‖f (x+h)‖ := by rw [action,norm_mul,phase_norm,one_mul]

def Periodic {α : Type} (g : Vec d → α) : Prop := ∀ x n, g (x+castZ n) = g x

namespace Conditions
variable (h : Conditions M B θ f)
include h

theorem left_zero (x : Vec d) : B 0 x = 0 := by
  have he := h.add_left 0 0 x
  rw [zero_add] at he
  linarith

theorem action_zero (g : Vec d → ℂ) : action B 0 0 g = g := by
  funext x
  simp [action,h.left_zero]

theorem compose (s t : Vec d) (k l : Z d) (g : Vec d → ℂ) (x : Vec d) :
    action B s k (action B t l g) x =
      Gowers.e (-(B t s + dot l s)) * action B (s+t) (k+l) g x := by
  simp only [action,h.add_left,h.add_right,dot_add,dot_sum,add_assoc,← mul_assoc,← phase_add]
  congr 2
  ring

theorem preserves (s : Vec d) (k : Z d) : Automorphic B θ (action B s k f) := by
  intro x n
  rw [action,add_right_comm x (castZ n) s,h.shift,h.add_left,h.add_right,dot_add,dot_cast,
    action]
  have he : -(B s x + B s (castZ n) + (dot k x + ↑(∑ i, k i * n i))) =
      -(B s x + dot k x) + -B s (castZ n) + ↑(-(∑ i, k i * n i)) := by push_cast; ring
  rw [he,phase_add,phase_int,mul_one,phase_add,phase_add,Gowers.e_neg (B s (castZ n))]
  have hc := unit_cancel (phase_norm (B s (castZ n)))
  linear_combination θ n * Gowers.e (B x (castZ n)) * Gowers.e (-(B s x + dot k x)) * f (x+s) * hc

theorem reindex (s : Vec d) (k n : Z d) (x : Vec d) :
    action B (s+castZ n) (k + M *ᵥ n) f x =
      (θ n * Gowers.e (B s (castZ n))) * action B s k f x := by
  rw [action,← add_assoc,h.shift,h.add_left,h.add_left,dot_sum,h.matrix,action,phase_add
    (B x (castZ n)) (B s (castZ n))]
  have he : -(B s x + B (castZ n) x + (dot k x + (B x (castZ n) - B (castZ n) x))) =
      -(B s x + dot k x) + -B x (castZ n) := by ring
  rw [he,phase_add,Gowers.e_neg (B x (castZ n))]
  have hc := unit_cancel (phase_norm (B x (castZ n)))
  linear_combination θ n * Gowers.e (B s (castZ n)) * Gowers.e (-(B s x + dot k x)) * f (x+s) * hc

theorem periodic_pair {g g' : Vec d → ℂ} (hg : Automorphic B θ g)
    (hg' : Automorphic B θ g') : Periodic (fun x => conj (g x) * g' x) := by
  intro x n
  dsimp only
  rw [hg x n,hg' x n,map_mul]
  have hn := unit_cancel (show ‖θ n * Gowers.e (B x (castZ n))‖ = 1 by
    rw [norm_mul,h.norm_phase,phase_norm,one_mul])
  linear_combination conj (g x) * g' x * hn

theorem norm_periodic : Periodic (fun x => ‖f x‖) := by
  intro x n
  simp only [h.shift x n,norm_mul,h.norm_phase,phase_norm,one_mul]

end Conditions
#print axioms Conditions.compose
#print axioms Conditions.preserves
#print axioms Conditions.reindex
end Cyclic.Sharp.Twist
