import OrdersWalkBoundExcess

/-! Apply packing to the entire distribution by using
the zero projection. At this scale, the entropy of the small
domain fits into the same information allowance. -/
noncomputable section
namespace Cyclic.Orders.Joint.Walks
open Finset Balls
open NearFour.Metric.Record (margin margin_eq mulBase budget)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {j u m n l s d t e : ℕ}



open NearFour.Metric.Record (value_margin popular card_ratio)
variable {I V H α : Type} [Fintype I] [Nonempty I] [AddCommGroup V] [AddCommGroup H]
    [Fintype H] [Fintype α] {B : Balls V} {π : V →+ H} {X : I → V}

omit [Nonempty I] in
theorem compress {μ : Law I} {S : I → Prop}
    (hx : 100 ≤ (2:ℕ)^u)
    (h : B.value μ X (j+1) t < (width u:ℝ)/10)
    (hmove : ∀ a b, S a → S b → B.moves (powerLaw μ (j+1)) (walk X (j+1))
      (X a-X b) t (4*penalty u)) :
    ∃ T : Finset V, T.card < width u ∧ ∀ a b, S a → S b →
      B.spans T (width u*t+width u*t+t) (X a-X b) := by
  let Z : V →+ ZMod 1 := 0
  have hz : B.reads Z := fun _ => rfl
  let D : Set V := {z | ∃ a b, S a ∧ S b ∧ X a-X b=z}
  let p := powerLaw μ (j+1)
  let f := walk X (j+1)
  have hm : 10 ≤ width u := (by norm_num : 10 ≤ (100:ℕ)^4).trans (Nat.pow_le_pow_left hx _)
  have hb : 0 < (width u:ℝ)/10 := by
    have : 0 < width u := by omega
    positivity
  obtain ⟨M,_,k,hk,hi⟩ := B.record_low p f t h
  have hc : p.IC k - p.ent (Z ∘ f) ≤ (width u:ℝ)/10 :=
    (sub_le_self _ (p.ent_nonneg _)).trans hi.le
  obtain ⟨T,_,ht,hs⟩ := B.compression Z hz hk hb hc
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (penalty_pos u).le)
    D (t:=t) (by rintro z ⟨a,b,ha,hb,rfl⟩;exact hmove a b ha hb) (fun _ _ => rfl)
    (width u) (width_penalty _) (small_exp hm)
  exact ⟨T,ht,fun a b ha hb => hs _ ⟨a,b,ha,hb,rfl⟩⟩

#print axioms compress
end Cyclic.Orders.Joint.Walks
end
