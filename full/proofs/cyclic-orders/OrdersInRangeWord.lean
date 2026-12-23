import OrdersChartRestriction

/-! Only pairs whose measured difference is in the
grid range occur in the catalogue. This includes the raw
endpoint pair in the final comparison. -/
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

def Matched (W : X →+ V) (Z : ZMod p → V) (q : Pairs p) :=
  ∀ j, ∃ x, Z (q.plus j)-Z (q.minus j) = W x

def Tested (π : E →+ G) (B a : ℕ) (R τ : ℝ) (D : I → Prop)
    (P : I → ZMod p → Prop) (Z : ZMod p → V) (F : I → ZMod p → G)
    (W : X →+ V) :=
  1 ≤ a ∧ ∀ q : Pairs p, (∀ j, (q.weight j).natAbs ≤ (B+1)^5*a) →
    Matched W Z q → pr (Fails π R D P Z F q) ≤ τ

omit [Nonempty C] in
theorem matched_words (h : Tested π B a R τ D P Z F W)
    (q : C → Pairs p) (hq : ∀ c j, ((q c).weight j).natAbs ≤ (B+1)^5*a) :
    pr (fun i => ∃ c, Matched W Z (q c) ∧ Fails π R D P Z F (q c) i) ≤
      Counting.size C * τ := by
  apply Cube.pr_union_bound
  intro c
  by_cases hc : Matched W Z (q c)
  · exact (Cube.pr_mono (fun _ hh => hh.2)).trans (h.2 _ (hq c) hc)
  let q₀ : Pairs p := ⟨0,0,0⟩
  have h₀ : Matched W Z q₀ := fun j => ⟨0,by simp [q₀]⟩
  exact (Cube.pr_mono (fun _ hh => (hc hh.1).elim)).trans (h.2 q₀ (by simp [q₀]) h₀)

def Allowed (W : X →+ V) (Z : ZMod p → V) (e : Edge p B) :=
  ∃ x, Z e.head-Z e.tail = W x

theorem Edge.allowed {e : Edge p B} {x : X} (h : e.reads Z (W x)) : Allowed W Z e :=
  ⟨e.den • x,h.trans (map_nsmul W _ _).symm⟩

theorem triangle_matched {x y z : Edge p B} (hx : Allowed W Z x)
    (hy : Allowed W Z y) (hz : Allowed W Z z) :
    Matched W Z (Frame.word (triangle x y z) coeff₃) := by
  intro j
  fin_cases j <;> first | exact hx | exact hy | exact hz

theorem steps_matched {x y z w : Edge p B} {t u : ZMod p} {j : X}
    (he : Z t-Z u = W j) (hx : Allowed W Z x)
    (hy : Allowed W Z y) (hz : Allowed W Z z) (hw : Allowed W Z w) :
    Matched W Z (Frame.word (steps t u x y z w) (coeff₅ a)) := by
  have h : Allowed W Z (raw B t u) := ⟨j,he⟩
  intro i
  fin_cases i <;> first | exact h | exact hx | exact hy | exact hz | exact hw

#print axioms matched_words
end Cyclic.Orders.Joint.Catalogue
end
