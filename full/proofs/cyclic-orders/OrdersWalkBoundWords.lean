import OrdersWalkBoundSpan

/-! Project the subset sums and record both signs with
one integer coefficient per element, even when projections repeat. -/
noncomputable section
namespace Cyclic.Orders.Joint.Walks
open Finset Balls
open NearFour.Metric.Record (margin margin_eq mulBase budget)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {j u m n l s d t e : ℕ}



open Ordered (Idx)
open Denom.Exact (IBox ev enum total_box)
open NearFour.Exact.Spectral (boxBalls)
variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
    {B : Balls V} {f : H → V}

lemma project_box {G : Type} [AddCommGroup G] (L : V →+ G)
    {P : Fin d → V} {x : V} (h : IBox n P x) : IBox n (L ∘ P) (L x) := by
  obtain ⟨z,hz,rfl⟩ := h
  exact ⟨z,hz,by simp only [ev,map_sum,map_zsmul,Function.comp_apply]⟩

omit [Fintype H] in
lemma project_span {T : Finset (H × V)} {x : H × V} (h : (B.graph H).spans T t x) :
    ∃ y, IBox 1 (Prod.snd ∘ enum T) y ∧ B.near t (x.2 - y) := by
  obtain ⟨a,ha,b,hb,_,he⟩ := h
  exact ⟨_,project_box (AddMonoidHom.snd H V) ((total_box ha).sub (total_box hb)),he⟩

lemma from_radius {W : Fin d → V} {x : V} (h : (boxBalls e W).near t x)
    (ht : t ≤ 2^s) : IBox (s+e) W x := by
  obtain ⟨z,hz,he⟩ := h
  refine ⟨z,?_,he⟩
  intro i
  rw [pow_add]
  exact (hz i).trans (Nat.mul_le_mul_right _ ht)

#print axioms project_span
#print axioms from_radius
end Cyclic.Orders.Joint.Walks
end
