import OrdersWordRankAbsolute
import OrdersWindowFifth

/-! Extract an actual progression on retained original labels
from any counting bound on a popular part of the small table. -/
noncomputable section
namespace Cyclic.Orders.Joint.Gain
open Finset Sharp
open Cube (pr pr_mono pr_range pr_congr pr_pair pr_pair_rev)
open Counting (size)
open scoped Classical BigOperators
set_option autoImplicit false
variable {X Z I V : Type} [Fintype X] [Fintype I] [Fintype Z] [Fintype V]
    [Nonempty X] [Nonempty I] [Nonempty Z] {n t k s : ℕ} {r α : ℝ}

open Response (Point)
open Denom.Exact (ev IBox)
open Cyclic.Orders.Joint.Packing (Growth)
variable {p d l b : ℕ} [Fact (Nat.Prime p)]


def Counts (n l d b k s t : ℕ) :=
  ∀ (A : Corners.Triple (2*2^l) → Prop) (q : Corners.Triple (2*2^l) → ℝ) (P : Fin d → ℝ),
    eps (n+4) ≤ pr A → Window.Lines A q (IBox b P) →
    ∃ (S : Corners.Triple (2*2^l) → Prop) (D : ℕ) (E : ℝ → Prop), (∀ x, S x → A x) ∧
      eps t ≤ pr S ∧ 1 ≤ D ∧ (∀ x, S x → E (D • q x)) ∧ Growth s k E

theorem recover (h : Counts n l d b k s t) (hs : 1 ≤ s) (hk : k+1 ≤ 2^s)
    {A : Point (ZMod p) → Prop} {f : Point (ZMod p) → ℝ} {P : Fin d → ℝ}
    (hA : Window.Local n l A f (IBox b P)) :
    ∃ d' ≤ k, ∃ (V : Fin d' → ℝ) (z : ℝ → Fin d' → ℤ),
      (∀ y j, (z y j).natAbs ≤ 2^s) ∧
      eps (t+s+(n+3)) ≤ pr (fun x => A x ∧ f x = ev V (z (f x))) := by
  obtain ⟨A',q,hμ,hL,_,hT⟩ := hA
  obtain ⟨S,D,E,hS,hν,hD,hm,hE⟩ := h A' q P hμ hL
  obtain ⟨j,hj,V,z,R,hz,hR,hρ,he⟩ := Packing.absolute q E hs hk hE S hν D hD hm
  refine ⟨j,hj,V,z,hz,hT (fun y => y = ev V (z y)) _ ?_⟩
  exact hρ.trans (pr_mono fun x hx => ⟨hS x (hR x hx),he x hx⟩)

#print axioms recover
end Cyclic.Orders.Joint.Gain
end
