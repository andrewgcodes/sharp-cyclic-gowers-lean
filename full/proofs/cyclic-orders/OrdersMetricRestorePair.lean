import OrdersMetricRestoreColumn

/-! Choose the frozen column inside actual agreement
fibres. Both tags on the second coordinate are fixed at once
and may depend on the first coordinate. -/
noncomputable section
namespace Cyclic.Orders.Joint.MetricWord
open Finset Sharp
open Cube (pr pr_mono)
open NearFour (Formal AxisFamily WordSplit Vec)
open NearFour.PairProof (Tag W Tags other signedWords signed_eval signed_valid signed_length)
open ScaledPair (NearBox)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n l j r s m d p b t e k A C L : ℕ}
variable {G : Type} [AddCommGroup G]
open NearFour.Metric (Close)
open NearFour (Lifts)
variable {V K : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup K]
    {Y : ZMod p → Vec s} [NeZero p] {B : AxisFamily n Y} {F : ZMod p → ZMod p → G}
    {U : Control G} {T : ZMod p → Prop} {f : G →+ K} {ρ : Vec r × Vec d →+ K}
    {cover : V →+ K} {R : ℝ} {q u : ℕ}
open ScaledPair (Pair)
open Response (Point)
open Response.Refine (Chosen)


variable {π : Vec r →+ G} {g : V →+ G} {X : Surface j e B F U T}

theorem Matched.twin (Q : Matched π g X b d) {E : Pair p → Prop}
    (h : ∀ x, T x → ScaledPair.rows E m x) (hm : 1 ≤ m) :
    ∃ (y : ZMod p) (S : ZMod p → Prop), eps (4*((b+m)+(j+n))) ≤ pr S ∧
      ∀ x, S x → Q.S x ∧ E (x,y) ∧
        eps (4*((b+m)+(j+n))) ≤ pr (fun z => E (x,z) ∧
          (X.s x).own z = (X.s x).own y ∧ B.tag z = B.tag y) := by
  let E' (z : Pair p) := Q.S z.1 ∧ E z
  have hE : eps (b+m) ≤ pr E' := ScaledPair.keep_rows
    (fun x hx => h x (X.rows (Q.active x hx))) Q.pop
  let σ : Tag j × Tag n ≃ Ordered.Idx (j+n) :=
    Fintype.equivOfCardEq (by simp [Tag,Ordered.Idx,pow_add])
  let tag (x z) := σ ((X.s x).own z,B.tag z)
  obtain ⟨y,S,hS,hs⟩ := slice (n:=b+m) (by omega) hE tag
  refine ⟨y,S,hS,?_⟩
  intro x hx
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hs x hx
  exact ⟨h₁,h₂,h₃.trans (pr_mono fun z hz => ⟨hz.1.2,Prod.mk.inj (σ.injective hz.2)⟩)⟩

#print axioms Matched.twin

end Cyclic.Orders.Joint.MetricWord
end
