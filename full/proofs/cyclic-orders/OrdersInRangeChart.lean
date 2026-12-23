import OrdersInRangeRestriction

/-! Only secants in the measured grid are needed for the
five-pair fit. The initial domain can be restricted first. -/
noncomputable section
namespace Cyclic.Orders.Joint.Chart
open Finset NearFour
open NearFour.ShortGrid (col stride radius stride_pos stride_upper combine Coeff graph)
open Sharp (eps)
open Rectify (Within inner)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r n K C B : ℕ} {b : Fin r → Vec r}
variable [NeZero p] {Z : ZMod p → Vec r}
open Catalogue (Index rate waste order Lawful)
open NearFour.Metric (Close)
open Cube (pr)
variable {E G I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
    [Fintype I] [Nonempty I] {π : E →+ G} {R L τ α : ℝ}
    {D : I → Prop} {P : I → ZMod p → Prop} {F : I → ZMod p → G}

theorem Data.restrict_matched (A : Data n K C Z)
    (hK : 2 ≤ K) (hC : K^7 ≤ C) (hr : 1000*r ≤ K) (hB : B+1 ≤ K) (hn : 2^n ≤ K)
    (hdiv : ∀ g : G, ∀ m : ℕ, 1 ≤ m → ∃ f, m • f = g)
    (hs : Stable n Z D P) (J : ℕ) [NeZero J] (hd : ∀ i, D i → 2*rate B ≤ pr (P i))
    (h : Catalogue.Tested π B (scalar K) R τ D P Z F A.vec)
    (hπ : Rectify.Long π L) (he : Gradient.Enough L ((B+1)^5) R)
    {E₀ : ZMod p × I → Prop}
    (hsub : ∀ x i, E₀ (x,i) → D i ∧ P i x)
    (hτ : 0 ≤ τ) (hα : 0 ≤ α) (hp : α ≤ pr E₀) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ order B ∧
    ∃ f : I → Coeff r →+ G, ∃ u : I → Coeff r → G, ∃ S : ZMod p × I → Prop,
      (∀ z, S z → E₀ z) ∧
      α^2-waste (Index B J) (1/(1+J*rate B)) τ ≤ (order B:ℝ)*pr S ∧
      ∀ x i, S (x,i) → Close π (Catalogue.radius (Fin r) B (scalar K) R)
        (m • F i x - (f i (A.fine x) + u i (A.coarse x))) :=
  Catalogue.restrict_matched hdiv (shifts K C A.axis) (extent K C A.axis) A.fine A.clock A.vec
    A.coarse (grid hK hC hr hB A.pos hn A.step A.graph_lift hs) J hd h
    (cover hK _ ) (wide hK hC A.pos) hπ he (fun _ => True) (fun x _ => A.parts.small x)
    (fun x y _ _ => A.difference x y) (fun x i hi => ⟨trivial,hsub x i hi⟩) hτ hα hp

#print axioms Data.restrict_matched
end Cyclic.Orders.Joint.Chart
end
