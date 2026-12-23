import OrdersOrientedChoices

/-! One seed and one response function per label for all live
words in the two directions, after the three label restrictions.
The common box retains its actual sampled rank. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts Freiman Separate)
open Menu (eval cost Offer shifted)
open Cyclic.Orders.Joint.Dilation (Seed Covers)
open Denom.Exact (IBox)

open Cyclic.Orders.Joint.Dilation (budget)
namespace Board
variable {p u h N M : ℕ} [Fact (Nat.Prime p)] {V : Type} [AddCommGroup V] [Module ℝ V]

structure Chosen (B : Board p V u h) (r l : ℕ) where
  σ : Seed p u h
  d : ℕ
  U : Fin d → V
  D : Point (ZMod p) → Prop
  C : Fin 3 → ZMod p → (Fin B.count → V) → V
  zero : ∀ i c, C i c 0 = 0
  sub : ∀ x, D x → B.refs.live x
  density : eps (B.l+3*(2*(B.n+B.n+B.l+1)+4)+1) ≤ pr D
  common : ∀ x, D x → Included (B.columns σ x) U r l
  offered : ∀ x, D x → ∀ i e, B.eligible i (label i x) e →
    Offer B.refs.live (label i) (B.columns σ) B.bits (label i x) e (C i (label i x) e)

set_option maxHeartbeats 1200000 in
theorem choose_all {a b m n r l : ℕ}
    (B : Board p V (2^(n*(budget a b*m))) (2*(budget a b*m)))
    (hb : B.Limit N M) (ht : B.t = n) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hp : 2^(n*(budget a b*m)) < p) (ha : (B.b+2*B.n+2)*B.m+4 ≤ n*(a*m))
    (hf : B.fee N M ≤ n*(b*m))
    (R : Menu.Draw p n a b m → ℕ) (U : ∀ σ, Fin (R σ) → V)
    (hc : ∀ x, B.refs.live x → 4/5 ≤ pr (fun σ => Included (B.columns σ x) (U σ) r l)) :
    ∃ Q : Chosen B r l, Q.d = R Q.σ := by
  have hA (i) := (B.labels_bound i).trans
    (Nat.pow_le_pow_right (by decide) (show (B.b+2*B.n+2)*B.m ≤ n*(a*m)-4 by omega))
  have h (i c e) (he : B.eligible i c e) (_ : e ≠ 0) :
      ∃ T : ZMod p → Prop, eps (n*(b*m)) ≤ pr T ∧ ∀ σ : Menu.Draw p n a b m,
        Covers T (2^n) σ → ∃ v, Offer B.refs.live (label i) (B.columns σ) B.bits c e v := by
    obtain ⟨T,hT,H⟩ := B.requested hb i c e he
    rw [ht] at H
    exact ⟨T,(eps_le hf).trans hT,H⟩
  obtain ⟨σ,F,C,h0,h₁,h₂,h₃,h₄⟩ :=
    Menu.jointly hn hm hp (by omega) B.refs.live B.refs.density label B.columns R U hc
      B.labels hA B.eligible B.labels_hit h
  exact ⟨⟨σ,R σ,U σ,F,C,h0,h₁,h₂,h₃,h₄⟩,rfl⟩

#print axioms choose_all
end Board
end Cyclic.Orders.Joint.Response
end
