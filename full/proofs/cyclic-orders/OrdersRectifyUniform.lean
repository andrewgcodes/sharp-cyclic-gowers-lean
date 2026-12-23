import OrdersRectifyDetect

/-! For an additive map with pointwise admissible values the
inner box has one small multiplier, at a cubic cost. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rectify
open Finset
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
  {π : E →+ G} {L R : ℝ} {M : ℕ}
variable {X I : Type} [AddCommGroup X] [Fintype I] [Nonempty I]
  {S T : X → Prop} {v : I → X}

theorem uniform (hv : Region S T v) (h : Long π L)
    (hM : 1 ≤ M) (hn : 0 ≤ R) (hL : (M:ℝ)^4*(4*R) ≤ L)
    (A : X →+ G) (ha : ∀ x, S x → Admissible π M R (A x)) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ M^3 ∧ ∀ x, T x → Close π (q*R) (q • A x) := by
  choose! z hz he using fun x hx => Rectify.split (ha x hx)
  let τ := fun x => A x - π (z x)
  have h₀ : TorsionAt M (0 - π 0) := ⟨1,le_rfl,hM,by simp⟩
  have hadd (x) (hx : T x) (i) : τ (x+v i) = τ x + τ (v i) := by
    have hh := separate h hL (hz _ (hv.moved x hx i)) ((norm_zero:‖(0:E)‖=0).le.trans hn)
      (hz x (hv.subset x hx)) (hz _ (hv.base i))
      (he _ (hv.moved x hx i)) h₀ (he _ (hv.subset x hx)) (he _ (hv.base i))
      (by rw [map_add,add_zero])
    simpa only [map_zero,sub_zero,add_zero] using hh
  obtain ⟨q,hq,hq',hv'⟩ := uniform_order hv τ he hadd
  refine ⟨q,hq,hq',?_⟩
  intro x hx
  have heq := hv' x hx
  unfold τ at heq
  rw [smul_sub,sub_eq_zero] at heq
  rw [heq]
  exact (show Close π R (π (z x)) from ⟨_,hz x (hv.subset x hx),rfl⟩).nsmul _

omit [Nonempty I] in
theorem uniform_axes {N : I → ℕ} (h : Long π L)
    (hM : 1 ≤ M) (hn : 0 ≤ R) (hL : (M:ℝ)^4*(4*R) ≤ L)
    (hD : 3*((M:ℝ)^3*R) ≤ L)
    (A : (I → ℤ) →+ G) (ha : ∀ x, Within N x → Admissible π M R (A x)) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ M^3 ∧ ∀ i, 1 ≤ inner N i →
      Close π ((M:ℝ)^3*R/inner N i) (q • A (Pi.single i 1)) := by
  obtain ⟨q,hq,hq',hh⟩ := uniform (central N) h hM hn hL A ha
  refine ⟨q,hq,hq',fun i hi => division h hD _ hi ?_⟩
  intro j hj
  have he := hh _ ((axis_iff _ i (j:ℤ)).mpr (by simpa using hj))
  rw [show Pi.single i (j:ℤ) = j • (Pi.single i 1 : I → ℤ) by
    funext k
    by_cases hki : k = i <;> simp [hki],map_nsmul,smul_comm q j] at he
  exact he.mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hq') hn)

#print axioms uniform
#print axioms uniform_axes
end Cyclic.Orders.Joint.Rectify
end
