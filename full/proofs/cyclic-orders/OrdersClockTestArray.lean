import OrdersClockTestJoin

/-! There is one integer test for a fixed number of
rows. In particular, the test matrix does not depend on how long
the words are later chosen to be. -/
noncomputable section
namespace Cyclic.Orders.Joint.Digits
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open NearFour (Vec Lifts Regular defect)
open NearFour.Slope (Y read alt4)
open Denom.Exact (ev IBox)
open NearFour.Exact.Spectral (boxBalls)
open NearFour.Metric (Close)
open Drift (step real project Space)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n k b m l d p r s e : ℕ} [NeZero m] [NeZero p]
   {W : Fin d → ℝ} {f : ZMod m → ℝ}

open NearFour.Three (Small)
open Menu (eval cost)

variable {N : ℕ}
open NearFour.Three (box_add box_sub)

open NearFour (Formal)
open NearFour.Three (Enforce)
open NearFour.Formal (eval_apply eval_map)
variable {X : Type} {q j : ℕ} {w : Formal (ZMod m)}



lemma array (F : Fin k → ZMod m → ℝ) (h : ∀ i, Description n W (F i)) :
    Measured (k*n) W F := by
  induction k with
  | zero =>
    rw [zero_mul]
    refine ⟨1,0,fun _ => 0,fun _ => ⟨0,by simp⟩,le_rfl,by simp,
      ⟨le_rfl,fun _ i => Fin.elim0 i,?_⟩,?_⟩
    · unfold Regular
      apply (card_le_univ _).trans
      simp
    exact fun _ _ _ _ _ i => Fin.elim0 i
  | succ k ih =>
    let f := fun _ : Unit => F 0
    let g := fun j : Fin k => F j.succ
    let σ : Fin (k+1) → Unit ⊕ Fin k := Fin.cases (Sum.inl ()) (fun j : Fin k => Sum.inr j)
    have he : F = Sum.elim f g ∘ σ := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [show (k+1)*n=n+k*n by ring,he]
    exact ((singleton (F:=f) (h 0)).join (ih g (fun j => h j.succ))).restrict σ

theorem simultaneous :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n m d e : ℕ} [NeZero m], 2 ≤ n → e ≤ n →
      m ≤ 2^(n^2+1) → d ≤ 2^(48*n) →
      ∀ {W : Vec d} {k : ℕ} {F : Fin k → ZMod m → ℝ},
      (∀ i, Walks.Palette n (boxBalls e W) (F i)) → Measured (k*C*n) W F := by
  obtain ⟨C,hC,h⟩ := cyclic
  refine ⟨C,hC,?_⟩
  intro n m d e _ hn he hm hd W k F hF
  rw [mul_assoc]
  exact array F (fun i => h hn he hm hd (hF i))

#print axioms simultaneous
end Cyclic.Orders.Joint.Digits
end
