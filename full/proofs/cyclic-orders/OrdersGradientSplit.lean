import OrdersGradientEndpoint

/-! Split an arbitrary fine difference by a single polynomial
integer. The two quotients lie in the translation range even
for negative entries and variable side lengths. -/
noncomputable section
namespace Cyclic.Orders.Joint.Gradient
open Finset Rectify
open Cube (pr)
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
  {π : E →+ G} {L R : ℝ} {M : ℕ}
variable {X I : Type} [AddCommGroup X] [Fintype I] [Nonempty I]
variable {J : Type}

theorem split_step {D : ℕ} (hD : 1 ≤ D) {N T : ℕ} (h : 2*N ≤ D*T) (ht : D ≤ T)
    (u : ℤ) (hu : u.natAbs ≤ 2*N) :
    ∃ k l : ℤ, k.natAbs ≤ T ∧ l.natAbs ≤ T ∧ u = D • k + l := by
  have hp : (0:ℤ) < D := by omega
  have hl : -(T:ℤ) ≤ u / D := by
    rw [Int.le_ediv_iff_mul_le hp,neg_mul,mul_comm,← Nat.cast_mul]
    omega
  have hr : u / D ≤ (T:ℤ) := by
    rw [← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul hp,add_mul,one_mul,mul_comm,← Nat.cast_mul]
    omega
  have hm := Int.emod_nonneg u hp.ne'
  have hn := Int.emod_lt_of_pos u hp
  exact ⟨u / D,u % D,by omega,by omega,by rw [nsmul_eq_mul,add_comm,Int.emod_add_mul_ediv]⟩

theorem split_pair {D : ℕ} (hD : 1 ≤ D) (N T : J → ℕ)
    (h : ∀ i, 2*N i ≤ D*T i) (ht : ∀ i, D ≤ T i)
    {x y : J → ℤ} (hx : Within N x) (hy : Within N y) :
    ∃ k l, Within T k ∧ Within T l ∧ x-y = D • k+l := by
  choose k l hk hl he using fun i => split_step hD (h i) (ht i) (x i-y i)
    (by have := hx i;have := hy i;omega)
  exact ⟨k,l,hk,hl,funext he⟩

#print axioms split_pair
end Cyclic.Orders.Joint.Gradient
end
