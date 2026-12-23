import OrdersDropMetricDefs
import ShortAnchors
import ShortTriple

/-! A short linear solve on coordinates propagates the metric radius only
through the number of basis elements. No norm on the readout is used. -/
noncomputable section
namespace Cyclic.Orders.Drop.Metric
open Finset Module Sharp Cube Ordered Coefficients Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
open Short

variable {I V : Type} [AddCommGroup V] [Module ℚ V]
  {d e n b t : ℕ} {B : Balls V} {P : Fin e → V}

omit [Module ℚ V] in
lemma exact_thick {x : V} (hx : RBox b P x) : Thick B t (RBox b P) x :=
  ⟨x,hx,by rw [sub_self]; exact B.zero _⟩

lemma span_thick (hB : Lift.Stable B) (hn : 2 ≤ n) (hd : d ≤ n)
    (v : I → X d) (hv : ∀ i, SmallVec (2^n) (v i)) (D : Mat d V)
    (hD : ∀ i, Thick B t (RBox (n^6) P) (D (v i))) (x : X d)
    (hx : x ∈ Submodule.span ℚ (Set.range v)) (hs : SmallVec (2^n) x) :
    Thick B (d*t) (RBox (n^30) P) (D x) := by
  obtain ⟨r,hr,g,_,_,h⟩ := short_basis_bits v hn hd hv
  obtain ⟨c,hc,he⟩ := h x hx hs
  have h6 : n ≤ n^6 := Nat.le_self_pow (by decide) _
  unfold Thick at hD
  choose y hy hy' using hD
  rw [← he,map_sum,show n^30 = (n^6)^5 by ring]
  refine ⟨_,box_combo_bits (hn.trans h6) (hr.trans (hd.trans h6)) hc
    (fun i => hy (g i)),?_⟩
  rw [←sum_sub_distrib]
  simp only [map_smul,← smul_sub]
  have ht := Lift.sum_near B _ (fun i => hB (c i) (hy' (g i))) univ
  rw [card_univ,Fintype.card_fin] at ht
  exact B.mono (Nat.mul_le_mul_right _ hr) ht

lemma small_perp (hn : 2 ≤ n) (hd : d ≤ n) (v : I → X d)
    (hv : ∀ i, SmallVec (2^n) (v i)) :
    ShortForms (2^(n^5)) (Submodule.span ℚ (Set.range v)).dualAnnihilator := by
  unfold SmallVec at hv
  choose q z hq _ hz he using hv
  have hr : Submodule.span ℚ (Set.range v) = Submodule.span ℚ (Set.range fun i => Short.rat (z i)) := by
    apply le_antisymm <;> apply Submodule.span_le.mpr <;> rintro _ ⟨i,rfl⟩
    · rw [← inv_smul_smul₀ (show (q i:ℚ) ≠ 0 from Nat.cast_ne_zero.mpr (hq i).ne') (v i),he]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    · dsimp only
      rw [← he]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  rw [hr]
  exact short_annihilator hn hd z hz

lemma test_room (hn : 2 ≤ n) : n+n+1 ≤ n^6 := by
  have h : n+n+1 ≤ n^3 := by nlinarith [Nat.mul_le_mul_right n (Nat.pow_le_pow_left hn 2)]
  exact h.trans (Nat.pow_le_pow_right (by omega) (by decide))

end Cyclic.Orders.Drop.Metric
end
