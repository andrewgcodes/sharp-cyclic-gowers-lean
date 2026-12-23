import OrdersControlMultiForm

/-! Normalize an orbit by the bounded representative over zero.
Left translation is a polynomial change of the readout and preserves
the step. The estimate is in the original chart. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Nil
set_option autoImplicit false
variable {d e L : ℕ} {G : Model d} {H : Type} [AddCommGroup H]

namespace Vertical
theorem left_form {f : Vec d → ℝ} (hf : Bin.Form G e f) (x : Vec d) :
    Bin.Form G e (fun y => f (G.mul x y)) :=
  Multi.sub_form (Multi.graded G) (G := G) (p := fun y => G.mul x y)
    (PolynomialOps.prod (Multi.graded G) (G := G) (p := fun _ => x) (q := id)
      (fun i => Bin.Form.const (x i)) (Bin.Form.variable_at G)) hf

theorem left_polynomial {g : H → Vec d} (h : G.Polynomial g) (x : Vec d) :
    G.Polynomial (fun y => G.mul x (g y)) := by
  intro j y t
  obtain ⟨c,hc,hr⟩ := h j y t
  exact ⟨_,(Model.Cube.const G x).mul hc,fun i => (hr i).mul_left x⟩

theorem left_bound (hc : G.ChartBound ((2:ℝ)^L)) {x y : Vec d}
    (hx : ‖x‖ ≤ (2:ℝ)^L) (hy : ‖y‖ ≤ (2:ℝ)^L) :
    ‖G.mul (G.inv x) y‖ ≤ (2:ℝ)^(L*((G.step+2)^2+1)) := by
  let M := (2:ℝ)^L
  have hM : 1 ≤ M := hc.one
  have hI : ‖G.inv x‖ ≤ M^(G.step+2) := by
    rw [pow_succ' M (G.step+1)]
    exact hc.inv_bound _ hM _ hx
  have hY : ‖y‖ ≤ M^(G.step+2) :=
    hy.trans (le_self_pow₀ hM (by omega))
  apply (hc.mul_bound _ (one_le_pow₀ hM) _ _ hI hY).trans
  rw [pow_mul (2:ℝ) L,pow_succ' M ((G.step+2)^2),← pow_mul M]
  have hn : (G.step+2)*(G.step+1) ≤ (G.step+2)^2 := by
    rw [sq]; exact Nat.mul_le_mul_left _ (by omega)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM hn) (zero_le_one.trans hM)

end Vertical

theorem NP.normalized {f : H → ℝ} (h : NP e L f) :
    ∃ d ≤ L, ∃ G : Model d, G.step = e ∧ G.ChartBound ((2:ℝ)^L) ∧
      ∃ r : H → Vec d, G.Polynomial r ∧ r 0 = 0 ∧
        (∀ x, ‖r x‖ ≤ (2:ℝ)^(L*((e+2)^2+1))) ∧
        ∃ F : Vec d → ℝ, Bin.Form G e F ∧ ∀ x, f x = F (r x) := by
  obtain ⟨d,hd,G,rfl,hc,g,hg,hb,F,hF,he⟩ := h
  exact ⟨d,hd,G,rfl,hc,_,Vertical.left_polynomial hg (G.inv (g 0)),G.inv_mul _,
    fun x => Vertical.left_bound hc (hb 0) (hb x),_,Vertical.left_form hF (g 0),
    fun x => by rw [G.mul_inv_cancel,he]⟩

#print axioms Vertical.left_bound
#print axioms NP.normalized
end Cyclic.Orders.Agreement
end
