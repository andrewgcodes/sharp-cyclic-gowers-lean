import OrdersRectifyPopular

/-! Box interpolation with an arbitrary translate and variable
pointwise multipliers. Both are eliminated before coordinate
division. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rectify
open Finset
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
  {π : E →+ G} {L R : ℝ} {M : ℕ}
open Cube (pr)
open Catalogue (rate)
variable {I : Type} [Fintype I] {H N : I → ℕ} {B : ℕ}

theorem interpolate (h : Long π L) (hR : 0 ≤ R)
    (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hN : ∀ i, 2*(B+1)*Fintype.card I*(B*N i) ≤ H i)
    (hL : (((M*M)*B:ℕ):ℝ)^4*(4*(M*R+M*R)) ≤ L)
    (hD : 3*((((M*M)*B:ℕ):ℝ)^3*(M*R+M*R)) ≤ L)
    (A : (I → ℤ) →+ G) (b : G)
    (hs : 3*rate B ≤ pr (fun z : Sample H => Admissible π M R (A (base z)-b))) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ ((M*M)*B)^3 ∧ ∀ i, 1 ≤ inner N i →
      Close π ((((M*M)*B:ℕ):ℝ)^3*(M*R+M*R)/inner N i)
        (q • A (Pi.single i 1)) :=
  uniform_axes h (Nat.mul_pos (Nat.mul_pos hM hM) hB) (by positivity)
    hL hD A (local_multiple hN A b hs)

#print axioms interpolate
end Cyclic.Orders.Joint.Rectify
end
