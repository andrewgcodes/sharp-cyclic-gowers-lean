import OrdersScaleChart

/-! At each displacement a fixed finite list represents the
possible increments. Only the index may depend on the row. -/
noncomputable section
namespace Cyclic.Orders.Joint.Comparison
open Finset
open Cube (pr)
open Rectify (Admissible Long Within)
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I C X V G E W : Type} [Fintype I] [Nonempty I] [Fintype C] [Nonempty C]
  [AddCommGroup X] [AddCommGroup G] [AddCommGroup V]
  [NormedAddCommGroup E] [NormedAddCommGroup W] {π : E →+ V} {β : W →+ G}
  {S : X → Prop} {D : I → Prop} {R L δ τ : ℝ} {M N : ℕ}
  {v : I → G →+ V} {A : I → X →+ V}

structure Reading (π : E →+ V) (M : ℕ) (R δ : ℝ) (C : Type)
    (D : I → Prop) (S : X → Prop) (v : I → G →+ V) (A : I → X →+ V) where
  list : X → C → G
  group : AddSubgroup G
  member : ∀ x c, list x c ∈ group
  pick : I → X → C
  good : X → I → Prop
  bound : ∀ x, S x → pr (fun i => D i ∧ ¬ good x i) ≤ δ
  agrees : ∀ x, S x → ∀ i, D i → good x i →
    Admissible π M R (v i (list x (pick i x)) - A i x)

def Detects (π : E →+ V) (β : W →+ G) (M N : ℕ) (R L τ : ℝ)
    (D : I → Prop) (v : I → G →+ V) (group : AddSubgroup G) :=
  ∀ g ∈ group, τ ≤ pr (fun i => D i ∧ Admissible π M R (v i g)) → Admissible β N L g

namespace Reading
variable (T : Reading π M R δ C D S v A)
def val (i : I) (x : X) := T.list x (T.pick i x)

omit [Fintype C] [Nonempty C] in
theorem pass {x y : X} (hx : S x) (hy : S y) (hs : S (x+y))
    (i : I) (hi : D i) (ha : T.good x i) (hb : T.good y i) (hc : T.good (x+y) i) :
    Admissible π (Gradient.three M) (Gradient.triple M R)
      (v i (Rectify.defect (T.val i) x y)) := by
  have hh := ((T.agrees x hx i hi ha).add (T.agrees y hy i hi hb)).sub
    (T.agrees _ hs i hi hc)
  rw [Rectify.defect,map_sub,map_add]
  rw [map_add (A i)] at hh
  unfold val
  convert hh using 1 <;> first | rfl | abel

#print axioms pass
end Reading
end Cyclic.Orders.Joint.Comparison
end
