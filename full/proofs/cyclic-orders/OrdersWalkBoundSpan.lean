import OrdersWalkBoundGraph

/-! The domain bound allows a literal low-rank
description for every difference in a popular subset. -/
noncomputable section
namespace Cyclic.Orders.Joint.Walks
open Finset Balls
open NearFour.Metric.Record (margin margin_eq mulBase budget)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {j u m n l s d t e : ℕ}



open Ordered (Idx)
open Denom.Exact (IBox ev enum total_box)
open NearFour.Exact.Spectral (boxBalls)
variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
    {B : Balls V} {f : H → V}

open NearFour.Metric.Record (dyadic)

theorem span (h : Palette n B f) (hn : 1 ≤ n) (hl : l ≤ n^2)
    (hH : Fintype.card H ≤ 2^(l+1)) :
    ∃ (S : H → Prop) (T : Finset (H × V)),
      eps (10001*n) ≤ pr S ∧ T.card ≤ factor₀*n^2 ∧ ∀ a b, S a → S b →
        (B.graph H).spans T (2^(radius₀*n)) ((a,f a)-(b,f b)) := by
  let π : H × V →+ H := AddMonoidHom.fst H V
  let X : H → H × V := fun x => (x,f x)
  obtain ⟨φ,hφ⟩ := difference_code h
  have hQ : 1 < mulBase 1*n := by
    apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ hn)
    unfold mulBase
    norm_num
  obtain ⟨u,hu,hx,hu'⟩ := dyadic hQ
  have hπ : ((B.scaled (n+n)).graph H).reads π := fun hp => hp.1
  have hi : Function.Injective (π ∘ X) := fun _ _ he => he
  have hα : Fintype.card (H × Idx n) ≤ 2^n*Fintype.card H := by
    rw [Fintype.card_prod,Fintype.card_fin,mul_comm]
  obtain ⟨S,T,hS,hT,hs⟩ := Walks.record (j:=16*u-1) φ hπ hi hφ hα hH hn hl hx (by omega)
  refine ⟨S,T,hS,hT.le.trans (width_bound hu'),?_⟩
  intro a b ha hb
  obtain ⟨U,hU,V₀,hV,h₁,h₂⟩ := hs a b ha hb
  refine ⟨U,hU,V₀,hV,h₁,?_⟩
  apply B.mono _ h₂
  rw [mul_comm (n+n)]
  exact radius_bound hn hu'

#print axioms span
end Cyclic.Orders.Joint.Walks
end
