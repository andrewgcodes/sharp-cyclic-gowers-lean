import OrdersMeetCorner

/-! Freeze the total and the three replacement sums.
The measurement scale has already been chosen, so the word length
can now cover all signed anchor combinations. -/
noncomputable section
namespace Cyclic.Orders.Joint.Meet
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open Denom.Exact (IBox)
open Cyclic.Orders.NearFour
open Cyclic.Orders.NearFour.Anchor (realZ)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {n p j r m d b l e k : ℕ} [NeZero p]



variable {B C J A : ℕ} {W : Vec d} {F : Ordered.Row 2 (ZMod p) ℝ}
  (R : Digits.Pair B C J A n e W F)

open Cyclic.Orders.NearFour.PairProof (Surface)
variable {R}

def SurfaceAt (J K : ℕ) :=
  ∀ {n p d B C A e : ℕ} [NeZero p], 2 ≤ n → 4*K ≤ A →
    ∀ {W : Vec d} {F : Ordered.Row 2 (ZMod p) ℝ}
      (R : Digits.Pair B C J A n e W F),
      let u := C*n^3
      ∃ (X : AxisFamily (K*n) (lift R.readout.z)) (U : Vec (u+u+u+u)),
        Bounded _ X ∧ Nonempty (Surface (tagCost J*n) n X (scaled R) U)

theorem surface (J : ℕ) : ∃ K : ℕ, tagCost J ≤ K ∧ SurfaceAt J K := by
  obtain ⟨K,hK,h⟩ := corners (tagCost J) (by unfold tagCost;omega)
  refine ⟨K,hK,?_⟩
  intro n p d B C A e _ hn ha W F R u
  have hu := Nat.mul_le_mul_right n (show J ≤ tagCost J by unfold tagCost;omega)
  obtain ⟨H⟩ := test R hn
  obtain ⟨X,hX,hp⟩ := h hn le_rfl (R.readout.tuple.mono hu) H
  have h₀ : 1 ≤ K*n := Nat.mul_pos (by unfold tagCost at hK;omega) (by omega)
  have h₁ : 4*(K*n) ≤ A*n := by rw [← mul_assoc];exact Nat.mul_le_mul_right _ ha
  obtain ⟨U,hU⟩ := PairProof.surface H h₀ h₁ hp
  exact ⟨X,U,hX,hU⟩

#print axioms surface
end Cyclic.Orders.Joint.Meet
end
