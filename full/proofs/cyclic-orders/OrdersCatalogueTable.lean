import OrdersCatalogueLaw

/-! Choose one rowwise lift at each successful displacement.
The candidate pairs themselves are common to all rows. -/
noncomputable section
namespace Cyclic.Orders.Joint.Catalogue
open Finset
open Cube (pr)
open Response (Pairs)
open Rectify (Admissible)
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p B J : ℕ} {V : Type} [AddCommGroup V]
variable {I X G E C : Type} [Fintype I] [Nonempty I] [Fintype C] [Nonempty C]
    [AddCommGroup X] [AddCommGroup G] [NormedAddCommGroup E]
    {π : E →+ G} {R δ τ : ℝ} {a : ℕ}
    {D : I → Prop} {P : I → ZMod p → Prop} {Z : ZMod p → V}
    {F : I → ZMod p → G} {W : X →+ V} {S : X → Prop}

def Grid (B : ℕ) (D : I → Prop) (P : I → ZMod p → Prop)
    (Z : ZMod p → V) (S : X → Prop) (W : X →+ V) (t : X → ZMod p) :=
  ∀ x, S x → ∀ i, D i → ∀ q : Pair (ZMod p) B,
    q.active (t x) (P i) → (q.edge (t x)).reads Z (W x)

theorem table [NeZero p] (J : ℕ) [NeZero J] (t : X → ZMod p)
    (hg : Grid B D P Z S W t) (F : I → ZMod p → G)
    (hf : ∀ i, D i → 2*rate B ≤ pr (P i))
    (hdiv : ∀ g : G, ∀ m : ℕ, 1 ≤ m → ∃ f, m • f = g) :
    Nonempty (Table B (Index B J) (1/(1+J*rate B)) D P Z F S W) := by
  obtain ⟨c,hc⟩ := catalogue D P X t hf J
  let ok := fun x i j => (c x j).active (t x) (P i)
  let live := fun x i => ∃ j, ok x i j
  have hit (i x) : ∃ j, live x i → ok x i j := by
    by_cases h : live x i
    · obtain ⟨j,hj⟩ := h
      exact ⟨j,fun _ => hj⟩
    exact ⟨Classical.arbitrary _,fun he => (h he).elim⟩
  choose b hb using hit
  let e := fun x j => (c x j).edge (t x)
  choose f h using fun i x => hdiv (F i (e x (b i x)).head - F i (e x (b i x)).tail)
    (e x (b i x)).den (e x (b i x)).pos
  refine ⟨⟨e,b,f,live,?_,?_,?_,?_⟩⟩
  · intro x _
    exact (Cube.pr_mono fun i hi => ⟨hi.1,fun j hj => hi.2 ⟨j,hj⟩⟩).trans (hc x)
  · intro x _ i _ hi
    exact ⟨(hb i x hi).2,(hb i x hi).1⟩
  · exact fun x hx i hi he => hg _ hx _ hi _ (hb i x he)
  exact fun x _ i _ _ => (h i x).symm

#print axioms table
end Cyclic.Orders.Joint.Catalogue
end
