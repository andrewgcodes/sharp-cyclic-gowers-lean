import OrdersCatalogueMarkov

/-! Simultaneous slope selection. For each fixed endpoint pair
the mass of failing occupied rows is small. This bound uses no
averaging over endpoints or threshold for their coarse class. -/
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

def waste (C : Type) [Fintype C] (δ τ : ℝ) := 2100*loss₃ C δ τ+4*loss₅ C δ τ

namespace Table
variable (T : Table B C δ D P Z F S W)
variable {U Y : Type} [Fintype U] [Nonempty U] [Fintype Y] [Nonempty Y]
    {L : ℝ} {N : ℕ}

omit [Nonempty C] in
theorem model (h : Lawful π B a R τ D P Z F)
    (v : Y → X) (u : U → X) (hu : ∀ i, S (u i)) (hv : ∀ j, S (v j))
    (hvv : ∀ i j, S (v i+v j)) (huv : ∀ i j, S (u i+v j))
    (hf : ∀ i, Gradient.Tests π ((B+1)^5) R (T.val i) v u →
      ∃ A : X →+ G, pr (fun z => ¬ Admissible π N L (T.val i (u z)-A (u z))) ≤ 1/100) :
    ∃ A : I → X →+ G, ∀ t y k l, Z t-Z y = W (a • k+l) →
      Rectify.Shift u k → Rectify.Shift u l →
      (∀ j, S (k+u j)) → (∀ j, S (l+u j)) →
      pr (fun i => (D i ∧ P i t ∧ P i y) ∧
        ¬ Admissible π (Gradient.total ((B+1)^5) N) (Gradient.cost ((B+1)^5) N a R L)
          (F i t-F i y-A i (a • k+l))) ≤ waste C δ τ := by
  choose! A hA using hf
  refine ⟨A,?_⟩
  intro t y k l he hk hl hk' hl'
  have h₁ := T.joint h u v hu hv hvv huv
  have h₂ := exclude (fun i => D i ∧ P i t ∧ P i y)
    (fun i (z : U × U) => ¬ Gradient.Join π ((B+1)^5) R
      (T.val i) a k l (F i t-F i y) (u z.1) (u z.2))
    (fun z => T.transfer h he (hk' z.1) (hu _) (hl' z.2) (hu _)) 4 (by norm_num)
  refine le_trans (Cube.pr_mono ?_) ((Cube.union_bound _ _).trans (add_le_add h₁ h₂))
  rintro i ⟨hi,h'⟩
  by_contra ha
  have ht := of_not_not fun ht => ha (.inl ⟨hi.1,ht⟩)
  exact h' (Gradient.endpoint _ _ _ _ _ _ _ hk hl (hA i ht)
    (of_not_not fun hq => ha (.inr ⟨hi,hq⟩)))

#print axioms model
end Table
end Cyclic.Orders.Joint.Catalogue
end
