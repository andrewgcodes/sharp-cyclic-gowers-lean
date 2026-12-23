import OrdersControlTorus

/-!
# Slices with scalar commutation errors

The slice parameter is last. Each new ordinary derivative prefixes
a parameter, so the tower is compatible with the ordinary recursion.
The first such derivative removes the phase ambiguity.
-/
noncomputable section
namespace Cyclic.Orders.Toral.Slices
open Sharp MeasureTheory
open scoped ComplexConjugate
set_option autoImplicit false
variable {X : Type} [AddCommGroup X] {k : ℕ} {f : X → X → ℂ}

def stage (f : X → X → ℂ) : ∀ k : ℕ, Args k X → X → ℂ
  | 0 => fun _ _ => 0
  | j+1 => fun a => derivs (f (a (Fin.last j))) (Fin.init a)

lemma first (a : Args 1 X) : stage f 1 a = f (a 0) :=
  derivs_zero _ _

lemma stage_more (k : ℕ) (hk : 1 ≤ k) : stage f (k+1) = more (stage f k) := by
  cases k with
  | zero => omega
  | succ j =>
    funext a
    simp only [stage,derivs_succ j,more]
    rfl

lemma unit (hb : ∀ a x, ‖f a x‖ ≤ 1) (a : Args k X) (x : X) : ‖stage f k a x‖ ≤ 1 := by
  cases k with
  | zero => simp [stage]
  | succ k => exact derivs_unit (hb _) _ _

lemma commute (a y : X) (g : X → ℂ) (x : X) :
    Gowers.delta y (Gowers.delta a g) x = Gowers.delta a (Gowers.delta y g) x := by
  simp only [Gowers.delta,map_mul,Complex.conj_conj,add_right_comm x y a]
  ring

lemma phase_cancel (a : X) (g : X → ℂ) (x : X) {c : ℂ} (hc : ‖c‖ = 1) :
    Gowers.delta a (fun z => c*g z) x = Gowers.delta a g x := by
  rw [Gowers.delta,Gowers.delta,map_mul,mul_mul_mul_comm,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,hc,one_pow,Complex.ofReal_one,one_mul]

variable [MeasurableSpace X] [MeasurableAdd₂ X]

lemma measurable (hf : Measurable (Function.uncurry f)) (k : ℕ) :
    Measurable (Function.uncurry (stage f k)) := by
  cases k with
  | zero => exact measurable_const
  | succ j =>
    have ha : Measurable (fun p : Args (j+1) X × X => p.1 (Fin.last j)) :=
      (measurable_pi_apply _).comp measurable_fst
    have hb : Measurable (fun p : Args (j+1) X × X => Fin.init p.1) :=
      measurable_pi_lambda _ fun i => (measurable_pi_apply _).comp measurable_fst
    exact (derivs_param j hf).comp (ha.prodMk (hb.prodMk measurable_snd))

lemma test_two (hf : Measurable (Function.uncurry f)) (hb : ∀ a x, ‖f a x‖ ≤ 1)
    (ht : ∀ a y, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x,
      Gowers.delta y (f a) x = c * Gowers.delta a (f y) x) :
    Family (stage f 2) := by
  refine ⟨measurable hf _,unit hb,f,hf,hb,?_⟩
  intro a y x
  obtain ⟨c,hc,he⟩ := ht (a 1) y
  have heq : Gowers.delta y (f (a 1)) = fun z => c * Gowers.delta (a 1) (f y) z := funext he
  rw [stage_more 1 le_rfl,more,first]
  change Gowers.delta y (Gowers.delta (a 0) (f (a 1))) x = _
  rw [commute,heq,phase_cancel _ _ _ hc,derivs_succ,more,derivs_succ,more,derivs_zero]
  rfl

theorem family (hf : Measurable (Function.uncurry f)) (hb : ∀ a x, ‖f a x‖ ≤ 1)
    (ht : ∀ a y, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x,
      Gowers.delta y (f a) x = c * Gowers.delta a (f y) x)
    (hk : 2 ≤ k) : Family (stage f k) := by
  induction k, hk using Nat.le_induction with
  | base => exact test_two hf hb ht
  | succ k hk ih => rw [stage_more k (by omega)];exact ih.more

#print axioms test_two
#print axioms family
end Cyclic.Orders.Toral.Slices
