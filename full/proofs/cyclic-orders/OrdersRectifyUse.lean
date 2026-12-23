import OrdersRectifyGrid

/-! A stable ordinary lift on a marked set gives the one-edge
witnesses needed by the scaled estimate, provided the coarse
coordinates are constant under each small allowed displacement. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rectify
open Finset
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
  {π : E →+ G} {L R : ℝ} {M : ℕ}
open NearFour (Vec Formal)
open NearFour.ShortGrid (combine Coeff Useful graph AWord)
variable {p r n B K : ℕ} [NeZero p] {I : Type}
    {χ : Fin r → ZMod p} {Y : ZMod p → Vec r}
    {S : Finset (ZMod p)} {tag : ZMod p → I}

lemma useful (h : ∀ x ∈ S, ∀ y ∈ S, ∀ v : Vec r, (x-y,v) ∈ graph χ →
    ‖v‖ ≤ Sharp.eps n → Y x-Y y = v ∧ tag x = tag y) :
    Useful n χ Y (restrict S tag) S := by
  intro x hx y hy v hv ht
  obtain ⟨he,h'⟩ := h _ hx _ hy _ hv ht
  exact AWord.edge (by simp [restrict,hx,hy,h']) he

lemma fine_coordinates (f : ZMod p → Coeff r) (β : Fin r → Vec r)
    (L : Vec r →ₗ[ℝ] Vec r)
    (hf : ∀ x i, (f x i:ℝ) = L (Y x) i)
    (hβ : ∀ i, L (β i) = Pi.single i 1)
    (w : Formal (ZMod p)) (z : Coeff r) (he : w.eval Y = combine β z) :
    w.eval f = z := by
  have h := congrArg L he
  rw [Formal.eval,NearFour.ShortGrid.combine_apply,map_sum,map_sum] at h
  funext i
  have hi := congrFun h i
  simp only [map_zsmul,map_sub,hβ,Finset.sum_apply,Pi.smul_apply,Pi.sub_apply,← hf] at hi
  simp [Pi.single_apply,zsmul_eq_mul] at hi
  apply Int.cast_injective (α:=ℝ)
  simp only [Formal.eval,Finset.sum_apply,Pi.smul_apply,Pi.sub_apply]
  simpa [zsmul_eq_mul] using hi

#print axioms useful
#print axioms fine_coordinates
end Cyclic.Orders.Joint.Rectify
end
