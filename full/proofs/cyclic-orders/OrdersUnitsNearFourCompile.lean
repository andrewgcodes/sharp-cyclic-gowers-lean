import OrdersUnitsNearFourEvaluate
import OrdersUnitsNearFourForm
import OrdersUnitsNearFourBounds

/-! Round the hidden quadratics in parallel. Substitute their bounded
remainders into the final frequency before rounding that polynomial.
No estimate on any original coefficient is used. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Gate.Compiler
open Finset
open scoped Classical
set_option autoImplicit false
variable {r s : ℕ}

lemma round_coeff (v : Vec s) :
    ∃ a b : Vec s, (∀ i, Z (a i)) ∧ (∀ i, |b i| ≤ 1) ∧ ∀ i, a i+b i = v i := by
  refine ⟨fun i => (⌊v i⌋:ℝ),fun i => Int.fract (v i),fun _ => ⟨_,rfl⟩,?_,?_⟩
  · intro i
    rw [abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  intro i
  exact add_sub_cancel (⌊v i⌋:ℝ) (v i)

lemma Form.round {f : Vec r → ℝ} (hf : Form f) :
    ∃ J E : Quad r, Whole J ∧ Small E ∧ ∀ x, eval J x + eval E x = f x := by
  obtain ⟨a,ha⟩ := hf
  choose J E hj he h using fun i => round_coeff (a i)
  refine ⟨J,E,hj,he,fun x => ?_⟩
  rw [← eval_add,show J+E = a from funext fun i => funext (h i),ha]

theorem compile_form (p : ℕ) (U : Vec s) {P : Vec r → ℝ} {Q : Fin s → Vec r → ℝ}
    (hP : Form P) (hQ : ∀ i, Form (Q i)) :
    ∃ G : Gate r s, ∀ R : ℝ, 1 ≤ R → ∀ (x : Vec r) (e : Vec s),
      ‖x‖ ≤ R → ‖e‖ ≤ R → (∀ i, ∃ a : ℤ, e i - Q i x = a) →
        ∃ w, ‖w‖ ≤ cost r s R ∧ Nil.integral (w-G.J x) ∧
          G.α x w = (p:ℝ) * (P x + ∑ i, U i * e i) := by
  choose J E hj he h using fun i => (hQ i).round
  have hm : Form (fun x => (p:ℝ) * (P x + ∑ i, U i * eval (E i) x)) := by
    apply Form.scale
    apply hP.add
    exact Form.sum (F := fun i x => U i * eval (E i) x)
      (fun i => Form.scale _ ⟨E i,fun _ => rfl⟩)
  obtain ⟨J₀,E₀,hj₀,he₀,h₀⟩ := hm.round
  obtain ⟨u,v,hu,hv,huv⟩ := round_coeff (fun i => (p:ℝ)*U i)
  let A : Plan r s := ⟨J,J₀,u,hj,hj₀,hu⟩
  let G := A.build (correction E₀ v) (correction_bound he₀ hv) (correction_lip he₀ hv)
  refine ⟨G,?_⟩
  intro R hR x e hx he' hi
  let w := fun i => e i - eval (E i) x
  refine ⟨w,?_,?_,?_⟩
  · have hz := zero_le_one.trans hR
    apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans (one_le_cost _ _ hR))).mpr
    intro i
    refine (abs_sub _ _).trans ((add_le_add ((Nil.abs_coord_le e i).trans he')
      ((he i).eval_bound hR hx)).trans ?_)
    exact (le_add_of_nonneg_right (by positivity)).trans (cost_envelope r s hR)
  · intro i
    change ∃ a : ℤ, e i - eval (E i) x - eval (J i) x = a
    rw [sub_sub,add_comm (eval (E i) x),h]
    exact hi i
  · change (eval J₀ x + ∑ i, u i * w i) + (eval E₀ x + ∑ i, v i*w i) = _
    rw [add_add_add_comm,h₀,← sum_add_distrib]
    have ht : (∑ i, (u i*w i + v i*w i)) = (p:ℝ) *
        ((∑ i, U i*e i) - ∑ i, U i*eval (E i) x) := by
      rw [← sum_sub_distrib,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← add_mul,huv]
      unfold w
      ring
    rw [ht]
    ring

#print axioms compile_form
end Cyclic.Orders.NearFour.Gate.Compiler
end
