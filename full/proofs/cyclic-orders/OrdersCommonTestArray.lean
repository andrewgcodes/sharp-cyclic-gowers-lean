import OrdersCommonTestMeasure

/-! Concatenate over the fixed rows. The bit cost is
independent of the number of coordinates in any one row. -/
noncomputable section
namespace Cyclic.Orders.Joint.CommonTest
open Finset
open NearFour (Vec Formal)
open Cube (pr)
open Ordered (Idx)
open Sharp (eps)
open Denom.Exact (IBox)
open Menu (eval)
open Digits (Measured)
open Cyclic.Orders.Joint.Batch (Family Rows Bundle unpack family project)
open Walks (Palette)
open Stencil (boxes)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n v l d k e b m s K J A B C : ℕ} [NeZero p] {W : Vec d}
    {I : Type} [AddCommGroup I] [Fintype I]



def entries (g : Fin k → ZMod p → Vec v) (i : Fin k × Fin v) (x : ZMod p) :=
  g i.1 x i.2

theorem many (g : Fin k → ZMod p → Vec v)
    (h : ∀ j, Relay.JointRead n W (g j)) :
    Measured (k*n) W (entries g) := by
  induction k with
  | zero =>
    rw [zero_mul]
    refine ⟨1,0,fun _ => 0,fun _ => ⟨0,by simp⟩,le_rfl,by simp,
      ⟨le_rfl,fun _ i => Fin.elim0 i,?_⟩,?_⟩
    · unfold NearFour.Regular
      apply (card_le_univ _).trans
      simp
    exact fun _ _ _ _ _ i => Fin.elim0 i.1
  | succ k ih =>
    let a := fun i x => g 0 x i
    let b := entries (fun j : Fin k => g j.succ)
    let σ : Fin (k+1) × Fin v → Fin v ⊕ (Fin k × Fin v) :=
      fun i => Fin.cases (Sum.inl i.2) (fun j => Sum.inr (j,i.2)) i.1
    have he : entries g = Sum.elim a b ∘ σ := by
      funext i
      obtain ⟨i,t⟩ := i
      cases i using Fin.cases <;> rfl
    rw [show (k+1)*n=n+k*n by ring,he]
    exact ((single (h 0)).join (ih _ (fun j => h j.succ))).restrict σ

theorem array :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n p d e v : ℕ} [NeZero p], 2 ≤ n → e ≤ n →
      p ≤ 2^(n^2+1) → v*d ≤ 2^(48*n) →
      ∀ {W : Vec d} {k : ℕ} {g : Fin k → ZMod p → Vec v},
      (∀ i, Palette n (boxes v e W) (g i)) → Measured (k*C*n) W (entries g) := by
  obtain ⟨C,hC,h⟩ := Relay.vector
  refine ⟨C,hC,?_⟩
  intro n p d e v _ hn he hp hd W k g hg
  rw [mul_assoc]
  exact many g (fun i => (h hn he hp hd (hg i)).1)

#print axioms array
end Cyclic.Orders.Joint.CommonTest
end
