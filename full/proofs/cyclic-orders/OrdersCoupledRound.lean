import OrdersNoiseFreeList
import OrdersGenerator

/-! Keep both the integral word and the error vector in
each short relation. The same rounded coefficients must correct
the two components. The resulting bound depends on their total
dimension, regardless of the periods. -/
noncomputable section
namespace Cyclic.Orders.Joint.Coupled
open Finset Function
open NearFour.Exact
open NearFour.Anchor (read read_apply input Z realZ realZ_bound)
open NearFour.Metric (Close)
open NearFour (Vec)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] {S : Set G} {m r K p : ℕ}
variable {π : Vec r →+ G} {u : Fin m → G} {H : ℝ}

section
open Module

def small (π : Vec r →+ G) (u : Fin m → G) (p : ℕ) (H : ℝ) : Set (Vec m × Vec r) :=
  {w | ∃ z : Z m, realZ z = w.1 ∧ read u z + π w.2 = 0 ∧
    ‖w.1‖ ≤ p ∧ ‖w.2‖ ≤ H}

def space (π : Vec r →+ G) (u : Fin m → G) (p : ℕ) (H : ℝ) :=
  Submodule.span ℝ (small π u p H)

lemma approximate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} [Fintype ι] {f : ι → E} {R : ℝ} (hR : 0 ≤ R) (hf : ∀ i, ‖f i‖ ≤ R)
    (c : ι → ℝ) (hs : Fintype.card ι ≤ m+r) :
    ‖(∑ i, c i • f i) - ∑ i, ⌊c i⌋ • f i‖ ≤ ((m:ℝ)+r)*R := by
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have hle (i : ι) (_ : i ∈ univ) : ‖c i • f i - ⌊c i⌋ • f i‖ ≤ R := by
    rw [← Int.cast_smul_eq_zsmul ℝ,← sub_smul,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [Int.lt_floor_add_one (c i)])).trans (hf i)
  apply (sum_le_sum hle).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hR

theorem round_pair {w : Vec m × Vec r} (h : w ∈ space π u p H) (hH : 0 ≤ H) :
    ∃ (z : Z m) (y : Vec r), read u z + π y = 0 ∧
      ‖w.1-realZ z‖ ≤ ((m:ℝ)+r)*p ∧ ‖w.2-y‖ ≤ ((m:ℝ)+r)*H := by
  obtain ⟨s,hs,hspan,hi⟩ := exists_linearIndependent ℝ (small π u p H)
  let _ := hi.finite
  let _ := Fintype.ofFinite ↥s
  have hcard : Fintype.card ↥s ≤ m+r := by
    simpa only [Vec,finrank_prod,finrank_pi,Fintype.card_fin] using hi.fintype_card_le_finrank
  have hw : w ∈ Submodule.span ℝ (Set.range (Subtype.val : ↥s → Vec m × Vec r)) := by
    rw [Subtype.range_val,hspan]
    exact h
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
  choose z hz he ha hb using fun i : ↥s => hs i.property
  refine ⟨∑ i, ⌊c i⌋ • z i, ∑ i, ⌊c i⌋ • i.val.2,?_,?_,?_⟩
  · rw [map_sum,map_sum,← sum_add_distrib]
    exact sum_eq_zero fun i _ => by rw [map_zsmul,map_zsmul,← smul_add,he i,smul_zero]
  · rw [← hc,map_sum]
    simp only [Prod.fst_sum,Prod.smul_fst,map_zsmul,hz]
    exact approximate (Nat.cast_nonneg _) ha c hcard
  rw [← hc]
  simp only [Prod.snd_sum,Prod.smul_snd]
  exact approximate hH hb c hcard

#print axioms round_pair
end

end Cyclic.Orders.Joint.Coupled
end
