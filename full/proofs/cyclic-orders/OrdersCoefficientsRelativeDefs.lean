import OrdersCoefficientsExactFourEnergy

/-! Line densities and triple probabilities both use the ambient
uniform measure. The same error predicate works in both directions. -/
noncomputable section
namespace Cyclic.Orders.Relative
open Finset Gowers NearFour.Exact
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p n d : ℕ} [NeZero p]
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]

def internal (E : ZMod p → Prop) (g : ZMod p → V) (R : V → Prop)
    (q : ZMod p × ZMod p × ZMod p) : Prop :=
  let h := q.1
  let x := q.2.1
  let z := q.2.2
  ((E x ∧ E (x+h)) ∧ (E z ∧ E (z+h))) ∧
    R (g x - g (x+h) - (g z - g (z+h)))

def Every (n : ℕ) (D : ZMod p → Prop) (g : ZMod p → V) (R : V → Prop) : Prop :=
  ∀ E : ZMod p → Prop, (∀ x, E x → D x) →
    (Cube.pr E * eps n / 2)^4 ≤ Cube.pr (internal E g R)

structure Hereditary (n : ℕ) (D : ZMod p × ZMod p → Prop)
    (ξ : ZMod p × ZMod p → V) (R : V → Prop) : Prop where
  horizontal : ∀ b, Every n (fun a => D (a,b)) (fun a => ξ (a,b)) R
  vertical : ∀ a, Every n (fun b => D (a,b)) (fun b => ξ (a,b)) R

variable {D D' : ZMod p × ZMod p → Prop} {ξ : ZMod p × ZMod p → V}
  {R : V → Prop} {S : W → Prop}

theorem Hereditary.restrict (h : Hereditary n D ξ R) (hD : ∀ z, D' z → D z) :
    Hereditary n D' ξ R :=
  ⟨fun b E hE => h.horizontal b E (fun a ha => hD (a,b) (hE a ha)),
   fun a E hE => h.vertical a E (fun b hb => hD (a,b) (hE b hb))⟩

theorem Every.map {T : ZMod p → Prop} {g : ZMod p → V}
    (h : Every n T g R) (F : V → W)
    (hf : ∀ a b c e, R (a-b-(c-e)) → S (F a - F b - (F c - F e))) :
    Every n T (fun x => F (g x)) S := by
  intro E hE
  exact (h E hE).trans (Cube.pr_mono fun _ hx => ⟨hx.1,hf _ _ _ _ hx.2⟩)

theorem Hereditary.map (h : Hereditary n D ξ R) (F : V → W)
    (hf : ∀ a b c e, R (a-b-(c-e)) → S (F a - F b - (F c - F e))) :
    Hereditary n D (fun z => F (ξ z)) S :=
  ⟨fun b => (h.horizontal b).map F hf,fun a => (h.vertical a).map F hf⟩

#print axioms Hereditary.map
end Cyclic.Orders.Relative
end
