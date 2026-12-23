import OrdersBalanceProduct
import OrdersQuantDefs

noncomputable section
namespace Cyclic.Orders.Nil
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


theorem Model.Hom.dist_bound {d e : ℕ} {G : Model d} {H : Model e} (φ : G.Hom H)
    {K : ℝ} (hk : 0 ≤ K) (h : ∀ b, ‖φ.toFun b‖ ≤ K * ‖b‖) (x y : Vec d) :
    H.dist (φ.toFun x) (φ.toFun y) ≤ K * G.dist x y := by
  apply le_mul_inf (G.costs_nonempty x y) hk
  rintro r ⟨z,hz,he⟩
  rw [H.dist_congr (.refl _) (φ.equiv he).symm]
  clear he
  induction hz with
  | refl => simp
  | @step y r _ b _ ih =>
    rw [φ.mul,mul_add]
    exact (H.dist_triangle _ (φ.toFun y) _).trans
      (add_le_add ih ((H.dist_step _ _).trans (h b)))
  | @back y r _ b _ ih =>
    rw [φ.mul,φ.inv,mul_add]
    refine (H.dist_triangle _ (φ.toFun y) _).trans (add_le_add ih ?_)
    rw [H.dist_symm]
    simpa only [H.mul_inv_cancel] using
      (H.dist_step (φ.toFun b) (H.mul (H.inv (φ.toFun b)) (φ.toFun y))).trans (h b)

namespace Interleaved
variable {ι H : Type} [Fintype ι] [AddCommGroup H] {d : ι → ℕ}
    (G : ∀ i, Model (d i))

lemma read_norm_le (x : Vec (dim d)) (i : ι) : ‖read G x i‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr (fun j => norm_le_pi_norm x (key G i j))

lemma norm_le_of_read {x : Vec (dim d)} {L : ℝ} (hl : 0 ≤ L) (h : ∀ i, ‖read G x i‖ ≤ L) :
    ‖x‖ ≤ L :=
  (pi_norm_le_iff_of_nonneg hl).mpr (all_keys G (fun i j =>
    (norm_le_pi_norm (read G x i) j).trans (h i)))

theorem distance (x y : Vec (dim d)) (i : ι) :
    (G i).dist (read G x i) (read G y i) ≤ (model G).dist x y := by
  simpa only [one_mul] using!
    (projection G i).dist_bound zero_le_one (fun b => by rw [one_mul]; exact read_norm_le G b i) x y

lemma common_step [Nonempty ι] {k : ℕ} (hs : ∀ i, (G i).step = k) :
    (model G).step = k := by
  change univ.sup (fun i => (G i).step) = _
  simp only [hs,sup_const univ_nonempty]

theorem chart_bound {M : ℝ} (hM : 1 ≤ M) (h : ∀ i, (G i).ChartBound M) :
    (model G).ChartBound M := by
  have hstep (i : ι) : (G i).step ≤ (model G).step :=
    le_sup (f := fun i => (G i).step) (mem_univ _)
  have hp := zero_le_one.trans hM
  refine ⟨hM,?_,?_⟩
  · intro R hR x y x' y' hx hy hx' hy'
    have hr := zero_le_one.trans hR
    apply norm_le_of_read G (by positivity)
    intro i
    change ‖read G _ i - read G _ i‖ ≤ _
    rw [read_mul,read_mul]
    refine ((h i).mul R hR _ _ _ _ ((read_norm_le G _ _).trans hx)
      ((read_norm_le G _ _).trans hy) ((read_norm_le G _ _).trans hx')
      ((read_norm_le G _ _).trans hy')).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (hstep i)) hp)
      (max_le_max (read_norm_le G (x-x') i) (read_norm_le G (y-y') i))
      (by positivity) (by positivity)
  · intro R hR x y hx hy
    have hr := zero_le_one.trans hR
    apply norm_le_of_read G (by positivity)
    intro i
    change ‖read G ((model G).inv x) i - read G ((model G).inv y) i‖ ≤ _
    rw [read_inv,read_inv]
    refine ((h i).inv R hR _ _ ((read_norm_le G _ _).trans hx)
      ((read_norm_le G _ _).trans hy)).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (hstep i)) hp)
      (read_norm_le G (x-y) i) (norm_nonneg _) (by positivity)

theorem polynomial (g : ∀ i, H → Vec (d i)) (hg : ∀ i, (G i).Polynomial (g i)) :
    (model G).Polynomial (fun x => pack G (fun i => g i x)) := by
  intro a x h
  choose c hc he using fun i => hg i a x h
  refine ⟨fun t => pack G (fun i => c i t),?_,fun t => equiv_pack G (fun i => he i t)⟩
  apply ((model G).cube_iff _).mpr
  refine all_keys G ?_
  intro i j
  simp only [model,weight_key,pack_key]
  exact (hc i).boolPoly j

#print axioms chart_bound
#print axioms distance
#print axioms polynomial
end Interleaved

end Cyclic.Orders.Nil
end
