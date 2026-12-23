import OrdersNearFourIntervalDefs
import Mathlib.Analysis.Normed.Group.Int

/-! Arithmetic of errors with real and residue components tied to the
same vector. Integer multiplication preserves the residue modulus. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Slope.Small
open Finset
open Denom.Exact (IBox)
set_option autoImplicit false
variable {r n : ℕ} {U : Vec r} {W : Submodule ℝ (Vec r)}
  {D E : ℝ} {x y : Y r}

lemma mono (h : Small U W D x) (hle : D ≤ E) : Small U W E x := by
  obtain ⟨z,hz,hh⟩ := h
  exact ⟨z,hz.trans hle,hh⟩

lemma neg (h : Small U W D x) : Small U W D (-x) := by
  obtain ⟨z,hz,he,w,hw,hi⟩ := h
  refine ⟨-z,by rwa [norm_neg],by rw [map_neg,he];rfl,-w,W.neg_mem hw,?_⟩
  convert (Coord.integral_zero.sub hi) using 1
  change -z + -w - -x.2 = _
  abel

lemma sub (h : Small U W D x) (k : Small U W E y) : Small U W (D+E) (x-y) := by
  obtain ⟨a,ha,he,w,hw,hi⟩ := h
  obtain ⟨b,hb,hf,v,hv,hj⟩ := k
  refine ⟨a-b,(norm_sub_le _ _).trans (add_le_add ha hb),by rw [map_sub,he,hf];rfl,
    w-v,W.sub_mem hw hv,?_⟩
  convert hi.sub hj using 1
  rw [Prod.snd_sub]
  abel

lemma add (h : Small U W D x) (k : Small U W E y) : Small U W (D+E) (x+y) := by
  simpa only [sub_neg_eq_add] using h.sub k.neg

lemma zsmul (h : Small U W D x) (l : ℤ) : Small U W ((l.natAbs:ℝ)*D) (l • x) := by
  obtain ⟨a,ha,he,w,hw,hi⟩ := h
  refine ⟨l • a,?_,by rw [map_zsmul,he];rfl,l • w,by rw [← Int.cast_smul_eq_zsmul ℝ];exact W.smul_mem _ hw,?_⟩
  · rw [norm_zsmul ℝ,Real.norm_eq_abs,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
    exact mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)
  change Coord.integral (l • a + l • w - l • x.2)
  rw [← smul_add,← smul_sub]
  intro i
  obtain ⟨n,hn⟩ := hi i
  refine ⟨l*n,?_⟩
  rw [Pi.smul_apply,hn,zsmul_eq_mul,Int.cast_mul]

lemma nsmul (h : Small U W D x) (a : ℕ) : Small U W ((a:ℝ)*D) (a • x) := by
  simpa only [Int.natAbs_natCast,natCast_zsmul] using h.zsmul a

lemma sum {I : Type} [Fintype I] {f : I → Y r} {R : I → ℝ}
    (h : ∀ i, Small U W (R i) (f i)) : Small U W (∑ i, R i) (∑ i, f i) := by
  classical
  suffices ∀ t : Finset I, Small U W (∑ i ∈ t, R i) (∑ i ∈ t, f i) from this univ
  intro t
  induction t using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨0,by simp,by simp,0,W.zero_mem,by simp⟩
  | @insert i t hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i).add ih

lemma of_box (W : Submodule ℝ (Vec r)) {q : ℝ} (h : IBox n U q) :
    Small U W ((2:ℝ)^n) (q,0) := by
  obtain ⟨a,ha,rfl⟩ := h
  let z : Vec r := fun i => a i
  refine ⟨z,?_,?_,0,W.zero_mem,?_⟩
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    change ‖(a i:ℝ)‖ ≤ _
    rw [Real.norm_eq_abs,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
    exact_mod_cast ha i
  · change ∑ i, U i * (a i:ℝ) = ∑ i, a i • U i
    exact sum_congr rfl fun i _ => by rw [zsmul_eq_mul,mul_comm]
  change Coord.integral (z + 0 - 0)
  rw [add_zero,sub_zero]
  exact fun i => ⟨a i,rfl⟩

#print axioms add
#print axioms sum
#print axioms zsmul
#print axioms of_box
end Cyclic.Orders.NearFour.Slope.Small
end
