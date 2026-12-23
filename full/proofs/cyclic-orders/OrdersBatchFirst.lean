import OrdersBatchWidth

/-! The private-row budget is fixed before the word
length is specified. An arbitrary number of scalar outputs up to
a linear bound share the same restricted indices and lists. -/
noncomputable section
namespace Cyclic.Orders.Joint.Batch
open Finset
open Cube (pr pr_mono)
open Sharp (eps)
open Denom.Exact (IBox)
open NearFour (Vec Formal)
open NearFour.Three (box_neg box_add box_sub)
open Walks (Palette)
open Stencil (boxes)
open Menu (eval cost)
open Ordered (Idx)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n v p A d e r k l j b s m : ℕ} [NeZero p]
  {I H : Type} [AddCommGroup I] [Fintype I] [AddCommGroup H] [Fintype H]
  {W : Vec d} {U : Vec r} {f : I → H → Vec v}


def rowWidth (C K n d v : ℕ) := C*(1+d+K*n*v*n)

theorem uniform (K A L : ℕ) (ha : 1 ≤ A) :
    ∃ C N : ℕ, 1 ≤ C ∧ ∀ {n d v : ℕ}, N ≤ n → 2 ≤ n → v ≤ A*n → d ≤ A*n^3 →
      ∀ {I H : Type} [AddCommGroup I] [Fintype I] [AddCommGroup H] [Fintype H]
        {W : Vec d} {e : ℕ} {f : I → H → Vec v}, e ≤ n →
      ∀ (F : Family n W e f) (R : Rows (K*n) W f),
        Nonempty (Bundle (pad F (Nat.le_add_right n (2*(K*n)))) R (L*n) (rowWidth C K n d v)) := by
  obtain ⟨C,N,hC,h⟩ := bound (width K L A+K*A) (by unfold width;omega)
  refine ⟨C,N,hC,?_⟩
  intro n d v hN hn hv hd I H _ _ _ _ W e f he F R
  obtain ⟨hs,hw,hk⟩ := rates (K:=K) (L:=L) ha (show 1 ≤ n by omega) hv hd he
  exact assemble F R hk (h hN hn hs hw)

theorem first :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ A L : ℕ, 1 ≤ A →
    ∃ C N : ℕ, 1 ≤ C ∧ ∀ {p n v d e : ℕ} [NeZero p], N ≤ n → 2 ≤ n → v ≤ A*n →
      d ≤ A*n^3 → e ≤ n → p ≤ 2^(n^2+1) →
    ∀ {I : Type} [AddCommGroup I] [Fintype I] {W : Vec d} {f : I → ZMod p → Vec v}
      (F : Family n W e f),
    ∃ R : Rows (K*n) W f,
      Nonempty (Bundle (pad F (Nat.le_add_right n (2*(K*n)))) R (L*n) (rowWidth C K n d v)) := by
  obtain ⟨K,hK,h⟩ := rows
  refine ⟨K,hK,?_⟩
  intro A L ha
  obtain ⟨C,N,hC,hU⟩ := uniform K A L ha
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.1 (NearFour.Extract.eventually_small (A^2) 4)
  refine ⟨C,max N M,hC,?_⟩
  intro p n v d e _ hN hn hv hd he hp I _ _ W f F
  have h₁ : v*d ≤ 2^(48*n) := by
    apply (Nat.mul_le_mul hv hd).trans
    rw [show A*n*(A*n^3) = A^2*n^4 by ring]
    exact (hM n (le_of_max_le_right hN)).trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨R⟩ := h hn he hp h₁ F
  exact ⟨R,hU (le_of_max_le_left hN) hn hv hd he F R⟩

#print axioms uniform
#print axioms first
end Cyclic.Orders.Joint.Batch
end
