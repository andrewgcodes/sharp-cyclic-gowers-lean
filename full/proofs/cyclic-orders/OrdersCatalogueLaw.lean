import OrdersCatalogueFive

/-! The hypothesis is per written word. A word does not need
to work on rows that omit any of its ten endpoints. -/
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

def Fails (π : E →+ G) (R : ℝ) (D : I → Prop) (P : I → ZMod p → Prop)
    (Z : ZMod p → V) (F : I → ZMod p → G) (q : Pairs p) (i : I) :=
  D i ∧ (∀ j, P i (q.ends j)) ∧ q.value Z = 0 ∧ ¬ Close π R (q.value (F i))

def Lawful (π : E →+ G) (B a : ℕ) (R τ : ℝ) (D : I → Prop)
    (P : I → ZMod p → Prop) (Z : ZMod p → V) (F : I → ZMod p → G) :=
  1 ≤ a ∧ ∀ q : Pairs p, (∀ j, (q.weight j).natAbs ≤ (B+1)^5*a) →
    pr (Fails π R D P Z F q) ≤ τ

structure Table (B : ℕ) (C : Type) (δ : ℝ) (D : I → Prop)
    (P : I → ZMod p → Prop) (Z : ZMod p → V) (F : I → ZMod p → G)
    (S : X → Prop) (W : X →+ V) where
  choices : X → C → Edge p B
  pick : I → X → C
  val : I → X → G
  good : X → I → Prop
  loss : ∀ x, S x → pr (fun i => D i ∧ ¬ good x i) ≤ δ
  active : ∀ x, S x → ∀ i, D i → good x i → (choices x (pick i x)).live (P i)
  step : ∀ x, S x → ∀ i, D i → good x i → (choices x (pick i x)).reads Z (W x)
  read : ∀ x, S x → ∀ i, D i → good x i → (choices x (pick i x)).reads (F i) (val i x)

omit [Nonempty C] in
theorem all_words (h : Lawful π B a R τ D P Z F)
    (q : C → Pairs p) (hq : ∀ c j, ((q c).weight j).natAbs ≤ (B+1)^5*a) :
    pr (fun i => ∃ c, Fails π R D P Z F (q c) i) ≤ Counting.size C * τ :=
  Cube.pr_union_bound fun c => h.2 (q c) (hq c)

end Cyclic.Orders.Joint.Catalogue
end
