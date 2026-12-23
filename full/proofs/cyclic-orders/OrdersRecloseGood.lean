import OrdersRecloseWide

/-! Trim all three directions at once, with the
same set of dual probes. On every retained line both
bounded discrepancies satisfying the angular inequalities
belong to their respective weak spaces. -/
noncomputable section
namespace Cyclic.Orders.Joint.Reclose
open Finset Module
open NearFour (Vec)
open Coord (integral)
open NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

open Pivot (axis expansion)
open Sharp (eps)

open Denom.Exact (ev)
open NearFour.Exact.KernelGrid (cast)
variable {d p n b r N M : ℕ} [Fact (Nat.Prime p)] {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (χ : Vec d →ₗ[ℝ] V) (s : Fin 3 → ℕ)
open Response (Point)
open Response.Refine (left right)
open Response.TripleSlope (companion)
open Capacity (offsets)
open Cube (pr)
variable {j v t : ℕ} {Z : Finset V} {D : Point (ZMod p) → Prop}
  (g : Fin d → Cells s → ZMod p) (U : Set (Vec d →ₗ[ℝ] ℝ))


variable (α : (Vec d →ₗ[ℝ] ℝ) → V → ℝ)

def blocked (t : ℕ) (Z : Finset V) (i : Fin 3) :=
  eitherBad U (slot s g (left i)) (slot s g (right i))
    (killed s g U (2^t) (left i)) (killed s g U (2^t) (right i)) α t Z

omit [NormedSpace ℝ V] in
theorem remove_blocked {m : ℕ} (hD : eps v ≤ pr D) (hs : ∀ i, s i ≤ r) (hz : Z.card ≤ 2^j)
    (hw : Wide s g U t m) (hc : labelCost r r t j + v + 6 ≤ m) :
    ∃ E, (∀ x, E x → D x) ∧ eps (v+1) ≤ pr E ∧
      ∀ x, E x → ∀ i, ¬blocked s g U α t Z i (companion i x) := by
  have hh (i l : Fin 3) :
      2^(labelCost (s i) (s l) t j + (v+3+1) + 2) ≤ (2:ℕ)^m := by
    apply Nat.pow_le_pow_right (by decide)
    have h₁ := Nat.mul_le_mul_left (t+2) (hs i)
    have h₂ := Nat.mul_le_mul_left (t+2) (hs l)
    unfold labelCost at hc ⊢
    omega
  refine trim hD _ (fun i => ?_)
  unfold blocked
  exact either_mass _ _ _ _ _ _ hz
    (fun z h he => (hh (left i) (right i)).trans (hw _ z h he))
    (fun z h he => (hh (right i) (left i)).trans (hw _ z h he))

#print axioms remove_blocked

end Cyclic.Orders.Joint.Reclose
end
