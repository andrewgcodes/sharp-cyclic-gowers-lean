import OrdersClockTestArray

/-! Measure the fixed stock of row and prototype tests.
All hypotheses on word length are postponed until after choosing the
tag, integer array and multiplier. -/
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



open Spread (Cycle)
variable {I : Type} [Fintype I] [AddCommGroup I]
    {g : I → ZMod m → ℝ} {F : Stack.Family n W e g} {K : ℕ}
    (D : Stack.Data n b W e g F K)

structure Witness (N : ℕ) where
  q : ℕ
  r : ℕ
  z : ZMod m → Fin r → ℤ
  tag : ZMod m → Idx N
  lo : 1 ≤ q
  hi : q ≤ 2^N
  tuple : Tuple N z
  test : ∀ (w : Formal (ZMod m)), w.Valid tag → w.eval z = 0 →
    ∀ j, w.length ≤ 2^j →
      Stack.Test W (j+1+N) g D.a (fun i => F.P (D.c i)) (q • w)

theorem witness :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n m d e : ℕ} [NeZero m], 2 ≤ n → e ≤ n →
      m ≤ 2^(n^2+1) → d ≤ 2^(48*n) →
      ∀ {I : Type} [Fintype I] [AddCommGroup I] {W : Vec d} {g : I → ZMod m → ℝ}
      {F : Stack.Family n W e g} {K b : ℕ} (D : Stack.Data n b W e g F K),
        Nonempty (Witness D (C*n)) := by
  obtain ⟨C,hC,h⟩ := simultaneous
  refine ⟨9*C+9*C,by omega,?_⟩
  intro n m d e _ hn he hm hd I _ _ W g F K b D
  let a := (fun i => g (D.a i))
  let c := (fun i => F.P (D.c i))
  have ha := h hn he hm hd (F:=a) (fun i => F.regular (D.a i))
  have hc := h hn he hm hd (F:=c) (fun i => F.reg (D.c i))
  obtain ⟨q,r,z,u,hq,hq',hz,ht⟩ := ha.join hc
  rw [add_mul]
  refine ⟨⟨q,r,z,u,hq,hq',hz,?_⟩⟩
  intro w hv hw j hj i
  have hh := ht w hv hw j hj
  exact ⟨by rw [Formal.eval_nsmul];exact hh (Sum.inl i),
    by rw [Formal.eval_nsmul];exact hh (Sum.inr i)⟩

#print axioms witness
end Cyclic.Orders.Joint.Digits
end
