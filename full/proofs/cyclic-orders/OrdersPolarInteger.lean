import OrdersPolarFifth

/-! After taking signed sums the clock coefficient
is an arbitrary integer. Its field image still separates
from the measured term at exactly the same tolerance. -/
noncomputable section
namespace Cyclic.Orders.Joint.Polarize
open Finset Gowers Cyclic.Orders.Flag Cyclic.Orders.Flag.Diag
open NearFour (Vec)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r m : ℕ}
open NearFour.Exact (Congruent Tracks)
open NearFour.Exact.Test (turn_add)
open Sharp (eps)
variable {d j : ℕ} {γ : Fin m → ZMod p} {χ : Fin d → ZMod p}
open NearFour.Exact.Test (turn_of_cast)
variable {k : ℕ} {i : Fin m} {B : ℝ}


lemma int_shift [NeZero p] (hi : γ i = 1) {l : Vec m} {y : ZMod p}
    (hl : Congruent γ y l) (u : ℤ) :
    ∃ z : ℤ, (u:ℝ)*l i - ((u:ZMod p).val:ℝ)*y.val/p = z := by
  obtain ⟨c,hc⟩ := hl i
  rw [hi,one_mul] at hc
  obtain ⟨q,hq⟩ := turn_of_cast (d:=u) (a:=(u:ZMod p)) rfl
  refine ⟨u*c+q*(y.val:ℤ),?_⟩
  rw [Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_natCast,← hc,← hq]
  ring

theorem restore_int [NeZero p] (hi : γ i = 1) {ξ : ZMod p} (u : ℤ)
    {V W : Vec m → ℝ} (he : ∀ l, W l = V l + (u:ℝ)*l i)
    (h : Tracks γ χ B W ξ) : Tracks γ χ B V (ξ - (u:ZMod p)) := by
  intro y l v hl hv
  obtain ⟨c,hc⟩ := int_shift hi hl u
  obtain ⟨q,hq⟩ := turn_add (ξ-(u:ZMod p)) (u:ZMod p) y
  rw [sub_add_cancel] at hq
  obtain ⟨a,ha⟩ := h y l v hl hv
  refine ⟨a+c-q,?_⟩
  have eq : (((ξ-(u:ZMod p)).val:ℝ)*y.val/p - V l - ((a+c-q:ℤ):ℝ)) =
      (ξ.val:ℝ)*y.val/p - W l - a := by
    rw [Int.cast_sub,Int.cast_add,← hc,← hq,he]
    ring
  rw [eq]
  exact ha

#print axioms int_shift
#print axioms restore_int

end Cyclic.Orders.Joint.Polarize
end
