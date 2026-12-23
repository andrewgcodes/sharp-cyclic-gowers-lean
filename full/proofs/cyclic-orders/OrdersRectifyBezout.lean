import OrdersRectifyEvent

/-! Correct the entire torsion cocycle by a single multiplier.
The Bézout coefficients are unrestricted. Only the final order
of the correction contributes to the error budget. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rectify
open Finset
open Cube (pr)
open Cyclic.Orders.Coefficients (weight log_superset weight_nn avg_sum_finset)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I X G : Type} [Fintype I] [Nonempty I] [AddCommGroup G] {D Q : ℕ}
variable [AddCommGroup X]

theorem bezout (v : I → X) (e : X → X → G) (S : X → Prop)
    (hs : ∀ x, S x → Shift v x)
    (ht : ∀ i j, TorsionAt Q (e (v i) (v j)))
    (hu : ∀ x, S x → ∀ i, TorsionAt Q (e x (v i)))
    (h₁ : ∀ x, S x → ∀ i j,
      e x (v i) + e (x+v i) (v j) = e x (v j) + e (x+v j) (v i))
    (h₂ : ∀ x y, S x → S y → S (x+y) → ∀ i,
      e x y + e (x+y) (v i) = e x (y+v i) + e y (v i)) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ Q^100 ∧ ∃ b : X → G,
      (∀ x, S x → TorsionAt (Q^2) (b x)) ∧
      ∀ x y, S x → S y → S (x+y) → m • e x y = b x+b y-b (x+y) := by
  let q := fun z : I × I => e (v z.1) (v z.2)
  let T := successful q Q
  obtain ⟨m,c,hm,hM,hc⟩ := least q (fun z => ht _ _)
  have H (j : ℕ) (hj : j ∈ T) :=
    exact_mode v (fun x y => j • e x y) S hs (mem_filter.mp hj).2
      (fun x hx a b => by rw [← smul_add,← smul_add,h₁ _ hx])
      (fun x y hx hy he a => by rw [← smul_add,← smul_add,h₂ _ _ hx hy he])
  choose! f hf he using H
  let b := fun x => ∑ i ∈ T, c i • f i x
  refine ⟨m,hm,hM,b,?_,?_⟩
  · intro x hx
    exact combination (fun i => e x (v i)) (hu x hx) T (fun i => f i x) c
      (fun i hi => hf i hi x hx)
  intro x y hx hy hxy
  unfold b
  rw [← natCast_zsmul, hc, sum_smul,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun i hi => by
    rw [mul_smul,natCast_zsmul,he _ hi x y hx hy hxy,smul_sub,smul_add]

#print axioms bezout
end Cyclic.Orders.Joint.Rectify
end
