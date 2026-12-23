import OrdersContrastMap

/-! Subtract all previously controlled errors together.
The loss is uniform over the subset of axes already used. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Sharp (eps)
open NearFour.Metric (Close)
open NearFour.ShortGrid (Coeff)
open NearFour.Slope (alt4 Quad)
open scoped Classical BigOperators
set_option autoImplicit false
namespace Contrast
variable {p d n : ℕ} {E G : Type} [NormedAddCommGroup E] [AddCommGroup G]
    {π : E →+ G} {R L : ℝ} {D : Point (ZMod p) → Prop}
    {f : Point (ZMod p) → G} {q : Point (ZMod p)}
    {X : ZMod p → ZMod p → Point (ZMod p)} {x y : ZMod p}

lemma subset_sum (π : E →+ G) (S : Finset (Fin 3)) (v : Fin 3 → G)
    (hR : 0 ≤ R) (h : ∀ i ∈ S, Close π R (v i)) :
    Close π (3*R) (∑ i ∈ S, v i) := by
  have hu : ∑ i ∈ S, v i = ∑ i, if i ∈ S then v i else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [hu]
  have hv (i : Fin 3) : Close π R (if i ∈ S then v i else 0) := by
    split
    · exact h i ‹_›
    exact ⟨0,by simpa using hR,map_zero _⟩
  simpa only [Fintype.card_fin,Nat.cast_ofNat] using
    Joint.Scale.sum_close π R (fun i => if i ∈ S then v i else 0) hv

theorem isolate {S : Finset (Fin 3)} {i : Fin 3} (hi : i ∉ S)
    (B : Fin 3 → Point (ZMod p) → G)
    (hF : Close π R (difference X q x y f)) {T : ℝ} (hT : 0 ≤ T)
    (hB : ∀ j ∈ S, Close π T (difference X q x y (B j)))
    (hs : Close π L (difference X q x y (f - ∑ j ∈ insert i S, B j))) :
    Close π (R+3*T+L) (difference X q x y (B i)) := by
  have hh := Rectify.sub (Rectify.sub hF (subset_sum π S _ hT hB)) hs
  rw [map_sub,sum_insert hi,map_add,map_sum] at hh
  convert hh using 1
  abel

#print axioms isolate
end Contrast
end Cyclic.Orders.Joint.Response
end
