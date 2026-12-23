import OrdersRectifyUnbased

/-! Division in the ambient group is used only for the final
coordinate slopes. The preceding correction is valid without it. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rectify
open Finset
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
  {π : E →+ G} {L R : ℝ} {M : ℕ}
variable {I : Type} [Fintype I] {J : Type} [Fintype J] [Nonempty J]

theorem slopes (hdiv : ∀ g : G, ∀ m : ℕ, 1 ≤ m → ∃ f, m • f = g)
    {S : (I → ℤ) → Prop} {N : I → ℕ} {v : J → I → ℤ}
    (hv : Region S (Within N) v) (h : Long π L)
    (hn : 0 ≤ R) (hL : (M:ℝ)^4*(4*R) ≤ L) (hR : 16*((M:ℝ)^100*R) ≤ L)
    (f : (I → ℤ) → G) (ha : ∀ x y, Valid S x y → Admissible π M R (defect f x y)) :
    ∃ b : I → G, ∀ x, Within N x →
      Admissible π (M^102) ((M:ℝ)^2 * loss I ((M:ℝ)^100*R))
        (f x - ∑ i, x i • b i) := by
  obtain ⟨m,hm,hM,c,hc⟩ := rectified hv h hn hL hR f ha
  choose b hb using fun i => hdiv (c i) m hm
  refine ⟨b,fun x hx => ?_⟩
  obtain ⟨j,hj,hj',he⟩ := hc x hx
  refine ⟨j*m,Nat.mul_pos hj hm,(Nat.mul_le_mul hj' hM).trans_eq (pow_add M 2 100).symm,?_⟩
  have hh (i) : m • (x i • b i) = x i • c i := by rw [smul_comm,hb]
  rw [mul_smul,smul_sub m,smul_sum]
  simp_rw [hh]
  exact he

#print axioms slopes
end Cyclic.Orders.Joint.Rectify
end
