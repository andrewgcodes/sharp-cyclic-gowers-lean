import OrdersMetricLiftResult

/-! An individual point in the second coordinate is
fixed on a popular sample of equal-tag pairs. All retained
rows have a large fibre for this point. -/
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


theorem slice {E : Pair p → Prop} (hn : 1 ≤ n) (hE : eps n ≤ pr E)
    (i : ZMod p → ZMod p → Ordered.Idx j) :
    ∃ (y : ZMod p) (S : ZMod p → Prop), eps (4*(n+j)) ≤ pr S ∧
      ∀ x, S x → E (x,y) ∧
        eps (4*(n+j)) ≤ pr (fun z => E (x,z) ∧ i x z = i x y) := by
  obtain ⟨y,hy⟩ := Return.collide (fun x z => E (x,z)) i hE
  let A x z := E (x,z) ∧ E (x,y) ∧ i x z = i x y
  let S x := eps (4*(n+j)) ≤ pr (A x)
  have hs : eps (4*(n+j)) ≤ pr S := by
    have h := Return.many A (by omega : 1 ≤ 2*(n+j)) hy
    rwa [show 2*(2*(n+j)) = 4*(n+j) by omega] at h
  refine ⟨y,S,hs,?_⟩
  intro x hx
  obtain ⟨_,_,he,_⟩ := Cube.pr_exists ((eps_pos _).trans_le hx)
  exact ⟨he,hx.trans (pr_mono fun _ h => ⟨h.1,h.2.2⟩)⟩

#print axioms slice

end Cyclic.Orders.Joint.MetricWord
end
