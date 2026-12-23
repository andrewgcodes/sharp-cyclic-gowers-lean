import OrdersPromoteRealize

/-! Selecting a basis from the actual words bounds the price of one
correction by the dimension of the old second layer. -/
noncomputable section
namespace Cyclic.Orders.Nil.Promote
open Finset Sharp.Vertical Module
open Model (face)
open scoped Classical
set_option autoImplicit false
variable {d i j B a : ℕ} {G H : Model d} {π : G.Hom H} {δ : ℝ}
  {s : Vertex a} {z : Vec d}

lemma Realized.sum {ι : Type} (T : Finset ι) (v : ι → Vec d) (hi : 1 ≤ i)
    (hv : ∀ t, Realized π s i (v t) δ) : Realized π s i (∑ t ∈ T, v t) (T.card * δ) := by
  induction T using Finset.induction_on with
  | empty =>
    rw [sum_empty,card_empty,Nat.cast_zero,zero_mul]
    exact Realized.deeper (H.level_zero _) le_rfl
  | @insert t T ht ih =>
    rw [sum_insert ht,card_insert_of_notMem ht,Nat.cast_succ,add_mul,one_mul,add_comm (_ * δ)]
    exact (hv t).add ih hi

lemma real_span_generators (G : Model d) (j B i : ℕ) :
    Submodule.span ℝ (realQ '' generators G j B i) = realSpace (filtration G j B i) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact realSpace_mem (Submodule.subset_span hx)
  apply realSpace_le
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x,hx,rfl⟩
  | zero => rw [realQ_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ih ig => rw [realQ_add]; exact Submodule.add_mem _ ih ig
  | smul r _ _ ih => rw [realQ_smul]; exact Submodule.smul_mem _ _ ih

variable (h : Upgrade G H j B π)

theorem Upgrade.realize_span (hj : 3 ≤ j) (hδ : 0 ≤ δ) (hb : Basic G a j B δ)
    (s : Vertex a) (hi : 2 ≤ i) (hs : s.card ≤ i) (hz : z ∈ realSpace (filtration G j B i)) :
    Realized π s i (extendQ (π.logQ h.cont) z)
      ((finrank ℚ (G.layerQ 2) : ℝ) * (4^i * δ)) := by
  let S := realQ '' generators G j B i
  obtain ⟨v,hv,hspan,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ S
  have hgen : Submodule.span ℝ S = realSpace (filtration G j B i) := real_span_generators G j B i
  have hcard : finrank ℝ (Submodule.span ℝ S) ≤ finrank ℚ (G.layerQ 2) := by
    rw [hgen,realSpace_finrank]
    apply Submodule.finrank_mono
    exact (antitone G j B hi).trans_eq (low_eq G hj B (by omega))
  rw [← hgen,← hspan] at hz
  obtain ⟨r,hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hz
  rw [← hr,map_sum]
  have hu (t) : Realized π s i (extendQ (π.logQ h.cont) (r t • v t)) (4^i * δ) := by
    obtain ⟨x,⟨l,hl,hx⟩,he⟩ := hv t
    rw [← he]
    rcases hl.eq_or_lt with rfl | hlt
    · exact h.realize hj hδ hb hx s hs (r t)
    apply Realized.deeper _ (by positivity)
    rw [h.layer]
    exact Submodule.smul_mem _ _ (realSpace_mem (antitone G j B hlt hx.mem))
  refine (Realized.sum univ _ (by omega) hu).mono ?_
  rw [card_univ,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)

#print axioms Upgrade.realize_span
end Cyclic.Orders.Nil.Promote
end
