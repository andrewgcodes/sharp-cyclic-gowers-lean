import OrdersRectifyAlgebra

/-! Detect the order on the entire inner set as the order of
one function. There is no upper bound on the number of inputs. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rectify
open Finset
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
  {π : E →+ G} {L R : ℝ} {M : ℕ}
open Cube (pr)
variable {X I : Type} [AddCommGroup X] [Fintype I] [Nonempty I]
  {S T : X → Prop} {v : I → X}

theorem detect (hv : Region S T v) (τ : X → G)
    (ha : ∀ x, T x → ∀ i, τ (x+v i) = τ x + τ (v i))
    (m : ℕ) (x : X) (hx : T x) (he : m • τ x ≠ 0) :
    1/(3:ℝ) ≤ pr (fun i => m • τ (v i) ≠ 0) := by
  let P := fun y => m • τ y ≠ 0
  have hs := hv.shift x hx P
  have hu := (Cube.union_bound _ _).trans (add_le_add hs
    (le_refl (pr (fun i => P (v i)))))
  have hall : pr (fun i => P (x+v i) ∨ P (v i)) = 1 := by
    apply (Cube.pr_congr _).trans (Cube.pr_true I)
    intro i
    apply iff_true_intro
    refine or_iff_not_imp_right.mpr fun hh => ?_
    have h₀ : m • τ (v i) = 0 := of_not_not hh
    unfold P
    rwa [ha _ hx,smul_add,h₀,add_zero]
  change 1/(3:ℝ) ≤ pr (fun i => P (v i))
  linarith only [hu,hall]

theorem uniform_order (hv : Region S T v) (τ : X → G)
    (ht : ∀ x, S x → TorsionAt M (τ x))
    (ha : ∀ x, T x → ∀ i, τ (x+v i) = τ x + τ (v i)) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ M^3 ∧ ∀ x, T x → q • τ x = 0 := by
  let f : Subtype T → G := fun x => τ x.val
  have h₀ : M.factorial • f = 0 := by
    funext x
    obtain ⟨m,hm,hM,he⟩ := ht _ (hv.subset _ x.property)
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp
      ((addOrderOf_dvd_iff_nsmul_eq_zero.mpr he).trans (Nat.dvd_factorial hm hM))
  have hp := Nat.pos_of_dvd_of_pos (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h₀)
    (Nat.factorial_pos _)
  refine ⟨addOrderOf f,hp,?_,fun x hx => congrFun (addOrderOf_nsmul_eq_zero f) ⟨x,hx⟩⟩
  refine charge _ (order_le (fun i => τ (v i)) (fun i => ht _ (hv.base i)))
    hp.ne' 3 (by decide) ?_
  intro m hm
  have hh : m • f ≠ 0 := mt addOrderOf_dvd_iff_nsmul_eq_zero.mpr hm
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hh
  simp only [addOrderOf_dvd_iff_nsmul_eq_zero,Nat.cast_ofNat]
  exact detect hv τ ha m x.val x.property hx

#print axioms uniform_order
end Cyclic.Orders.Joint.Rectify
end
