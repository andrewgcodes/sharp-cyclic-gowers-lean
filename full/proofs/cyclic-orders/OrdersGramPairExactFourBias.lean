import OrdersGramPairExactFourLocal
import OrdersGowersNearFour

/-! Rewrite the measured autocorrelation before freezing a base point.
Both copies of the guard are at the same argument in this step. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.GramPair
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

open U3.Analytic (row row_unit)
variable {p m : ℕ}

def orient (F : ZMod p → ℝ) (x t : ZMod p) : ℂ := ↑(row F t x)

def probe (guard : ZMod p → ℂ) (g : ZMod p → ℝ) (a : ZMod p) : ℂ := guard a * g a

lemma orient_bound {F : ZMod p → ℝ} (hF : Glue.unit F) (x t : ZMod p) :
    ‖orient F x t‖ ≤ 1 := by
  rw [orient,Complex.norm_real,Real.norm_eq_abs]
  exact row_unit hF t x

lemma probe_bound {guard : ZMod p → ℂ} (h : ∀ a, ‖guard a‖ ≤ 1) {g : ZMod p → ℝ}
    (hg : Glue.unit g) (a : ZMod p) : ‖probe guard g a‖ ≤ 1 :=
  mul_bdd (h a) (by rw [Complex.norm_real,Real.norm_eq_abs]; exact hg a)

def trial [NeZero p] (γ : Fin m → ZMod p) (B : Bil m) (b : ZMod p → Vec m)
    (guard : ZMod p → ℂ) (w F : ZMod p → ℝ) (x : ZMod p) : ℝ :=
  (pair (avg w (orient F x) (forward γ B b guard (fun a => F (x+a))))
    (probe guard (fun a => F (x+a)))).re

lemma trial_eq [NeZero p] (γ : Fin m → ZMod p) (B : Bil m) (b : ZMod p → Vec m)
    (guard : ZMod p → ℂ) (w f : ZMod p → ℝ) (u : ZMod p) :
    (𝔼 a, ‖guard a‖^2 * Test.bias γ w f (a,u) (fun l => B l (b a))) =
      𝔼 x, trial γ B b guard w (row f u) x := by
  simp only [trial,pair,avg,Test.bias,Spectrum.face_two,autocorrR,
    Complex.ofReal_expect,expect_mul,mul_expect,Complex.re_expect]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun a _ => ?_
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun t _ => expect_congr rfl fun x _ => ?_
  have hre (r : ℝ) (z : ℂ) : r * z.re = ((r:ℂ)*z).re := by simp [Complex.mul_re]
  rw [hre]
  apply congrArg Complex.re
  simp only [orient,forward,probe,row,map_mul,Complex.conj_ofReal,Complex.ofReal_mul,
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj,add_right_comm x t a,← add_assoc x a t]
  ring

lemma lower [NeZero p] {γ : Fin m → ZMod p} {B : Bil m} {b : ZMod p → Vec m}
    {guard : ZMod p → ℂ} {w F : ZMod p → ℝ} {x : ZMod p} {κ : ℝ}
    (h : ∀ a, ‖guard a‖ ≤ 1) (hF : Glue.unit F)
    (hk : 0 ≤ κ) (hx : κ ≤ trial γ B b guard w F x) :
    κ^2 ≤ ‖test w (orient F x) (fun v => conj (orient F x v)) (fun t v =>
      pair (forward γ B b guard (fun a => F (x+a)) t)
        (forward γ B b guard (fun a => F (x+a)) v))‖ :=
  amplify (probe_bound h (g := fun a => F (x+a)) (fun a => hF (x+a))) hk hx

#print axioms trial_eq
#print axioms lower
end Cyclic.Orders.NearFour.Exact.GramPair
end
