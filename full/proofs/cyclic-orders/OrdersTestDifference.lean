import OrdersTestInject

/-! The quotient of two approximate characters controls the
error detected on a witness, and cancels the original phase. -/
noncomputable section
namespace Cyclic.Orders.Joint.Test
open Finset
open Sharp (Grid Z phase)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {m n M J : ℕ} {I X W : Type} [Fintype X] [Fintype W]
namespace Signal

variable (f g : Signal m)
def ratio : Signal m where
  toFun z := f z * conj (g z)
  at_zero := by rw [f.at_zero,g.at_zero,map_one,mul_one]
  on_add x y := by rw [f.on_add,g.on_add,map_mul];ring
  unit x := by simp [f.unit,g.unit]

def err (x : Z m) (u : ℂ) := ‖u*f x-1‖

lemma chord (x : Z m) {u : ℂ} (h : ‖u‖=1) :
    (f.ratio g).length x = ‖u*f x-u*g x‖ := by
  rw [← mul_sub,norm_mul,h,one_mul,← mul_one ‖f x-g x‖,
    ← g.unit x]
  have he : ‖conj (g x)‖ = ‖g x‖ := RCLike.norm_conj _
  rw [← he,← norm_mul,sub_mul,Complex.mul_conj,Complex.normSq_eq_norm_sq,g.unit,one_pow,
    Complex.ofReal_one]
  rfl

lemma close (x : Z m) {u : ℂ} (h : ‖u‖=1) {δ : ℝ}
    (hf : f.err x u ≤ δ) (hg : g.err x u ≤ δ) :
    (f.ratio g).length x ≤ 2*δ := by
  rw [chord f g x h,two_mul,← dist_eq_norm]
  exact (dist_triangle _ 1 _).trans
    (add_le_add (by rw [dist_eq_norm];exact hf) (by rw [dist_comm,dist_eq_norm];exact hg))

lemma far (x : Z m) {u : ℂ} (h : ‖u‖=1) {δ : ℝ}
    (hf : (2+n)*(2*δ)+δ < f.err x u) (hg : g.err x u ≤ δ) :
    (2+n)*(2*δ) < (f.ratio g).length x := by
  rw [chord f g x h,← dist_eq_norm]
  exact lt_of_add_lt_add_right (hf.trans_le
    ((show f.err x u = dist (u*f x) 1 from (dist_eq_norm _ _).symm).le.trans
      ((dist_triangle _ (u*g x) _).trans (add_le_add le_rfl (by rw [dist_eq_norm];exact hg)))))

#print axioms chord
end Signal
end Cyclic.Orders.Joint.Test
end
