import OrdersWindowProduct

/-! Preserve all original labels and test arbitrary
families of them only after selecting the small domain. -/
noncomputable section
namespace Cyclic.Orders.Joint.Window
open Finset Sharp
open Cube (pr pr_mono pr_range pr_congr pr_pair pr_pair_rev)
open Counting (size)
open scoped Classical BigOperators
set_option autoImplicit false
variable {X Z I V : Type} [Fintype X] [Fintype I] [Fintype Z] [Fintype V]
    [Nonempty X] [Nonempty I] [Nonempty Z] {n t k s : ℕ} {r α : ℝ}



open NearFour.Sweep (site)
variable {p m : ℕ} [Fact (Nat.Prime p)] [NeZero m]

open Response (toSteps Point)
open Response.Return.Anchored.Plan.Packet (point)
open NearFour.Slope (alt4 Quad)

def Local (n l : ℕ) (D : Point (ZMod p) → Prop) (f : Point (ZMod p) → ℝ)
    (R : ℝ → Prop) :=
  ∃ (A : Corners.Triple (2*2^l) → Prop) (q : Corners.Triple (2*2^l) → ℝ),
      eps (n+4) ≤ pr A ∧ Lines A q R ∧ (∀ y, ∃ x, q y = f x) ∧
      ∀ (P : ℝ → Prop) (t : ℕ), eps t ≤ pr (fun i => A i ∧ P (q i)) →
        eps (t+(n+3)) ≤ pr (fun x => D x ∧ P (f x))

theorem reduce {l : ℕ} (hl : 2^l ≤ p) {D : Point (ZMod p) → Prop}
    {f : Point (ZMod p) → ℝ} {R : ℝ → Prop}
    (hf : (Cube.values (f ∘ (toSteps p).symm)).card ≤ 2^l) (hp : eps n ≤ pr D)
    (h : ∀ i a b q, Quad (D ∘ point i a b) q → R (alt4 (f ∘ point i a b) q)) :
    Local n l D f R := by
  have hh := hp.trans_eq (Ordered.pr_bij (toSteps p).symm D).symm
  obtain ⟨A,q,hμ,hL,hq,hT⟩ := small hl _ hf hh (product h)
  refine ⟨A,q,hμ,hL,?_,?_⟩
  · intro y
    obtain ⟨x,hx⟩ := hq y
    exact ⟨(toSteps p).symm x,hx⟩
  intro P t ht
  exact (hT P t ht).trans_eq (Ordered.pr_bij (toSteps p).symm
    (fun x => D x ∧ P (f x)))

#print axioms reduce
end Cyclic.Orders.Joint.Window
end
