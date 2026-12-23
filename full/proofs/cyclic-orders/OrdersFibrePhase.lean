import OrdersDefs
import GowersChoice

/-! Prescribed frequency graphs in any dimension. The zero alternating sum
in the character group is detected exactly, with no primality assumption. -/
noncomputable section
namespace Cyclic.Orders.Fibre
open Finset Gowers Gowers.Glue Counting
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

variable {p d k r : ℕ} [NeZero p] {H : Type} [AddCommGroup H] [Fintype H]

lemma twist_gate (P : Prop) (a y : ZMod p) (n : ℕ) :
    twist n (gate P a y) = gate P (((-1 : ℤ)^n) • a) y := by
  induction n with
  | zero => simp [twist]
  | succ n ih =>
    rw [twist_succ, ih, pow_succ, mul_neg_one, neg_smul]
    by_cases h : P <;> simp [gate,h,chi_neg_left]

lemma gates {ι : Type} (P : ι → Prop) (a : ι → ZMod p) (y : ZMod p) (s : Finset ι) :
    (∏ w ∈ s, gate (P w) (a w) y) = gate (∀ w ∈ s, P w) (∑ w ∈ s, a w) y := by
  induction s using Finset.induction_on with
  | empty => simp [gate,chi]
  | @insert i s hi ih =>
    rw [prod_insert hi,ih,sum_insert hi,forall_mem_insert]
    have h := gate_sub (P i) (∀ w ∈ s, P w) (a i) (-(∑ w ∈ s, a w)) y
    rw [sub_neg_eq_add] at h
    have h' (Q : Prop) (b : ZMod p) : conj (gate Q (-b) y) = gate Q b y := by
      by_cases hQ : Q <;> simp [gate,hQ,chi_neg_left]
    rwa [h'] at h

omit [Fintype H] in
theorem phase_cube (A : H → Prop) (ξ : H → ZMod p) (x : Params k H) (y : ZMod p) :
    cube (fun _ => graphPhase A ξ y) x.1 x.2 =
      gate (inside A x) (alt (fun w => ξ (slot w x))) y := by
  have hh (z : H) : graphPhase A ξ y z = gate (A z) (ξ z) y := rfl
  simp only [cube, hh, twist_gate]
  simpa only [mem_univ,true_implies,inside,alt,slot] using
    gates (fun w => A (slot w x)) (fun w => ((-1 : ℤ)^w.card) • ξ (slot w x)) y univ

theorem graph_orthogonality (hk : 0 < k) (A : H → Prop) (ξ : H → ZMod p) :
    (𝔼 y, U k (graphPhase A ξ y)^(2^k)) = Cube.pr (exactCube (d := k) A ξ) := by
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_expect, pr_expect, Complex.ofReal_expect, expect_prod]
  simp only [U_pow hk, mixed]
  rw [expect_comm]
  refine expect_congr rfl fun h _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun x _ => ?_
  have he (y : ZMod p) := phase_cube A ξ (h,x) y
  simp only [he,gate_mean]
  by_cases hz : exactCube A ξ (h,x)
  · rw [if_pos hz, Complex.ofReal_one]
    exact if_pos hz
  · rw [if_neg hz, Complex.ofReal_zero]
    exact if_neg hz

def deltaGraph (k : ℕ) (η : ℝ) := (η^3 / 64)^(2^(2^(k-1)+k))

theorem graph_mod (hd : d < k) {f : ZMod p → ℝ} (hf : unit f)
    {A : X p d → Prop} {ξ : X p d → ZMod p} {η : ℝ} (hη : 0 ≤ η)
    (ha : η/4 ≤ Cube.pr A) (hm : ∀ a, A a → η^2/16 ≤ freqMass f a (ξ a)) :
    deltaGraph k η ≤ Cube.pr (exactCube (d := k) A ξ) := by
  rw [← graph_orthogonality (by omega), deltaGraph, pow_add]
  let F := fun y => form (graphPhase A ξ y) (shiftedPair d f y)
  have h : η^3 / 64 ≤ 𝔼 y, ‖F y‖ := by
    apply le_trans _ (RCLike.norm_expect_le (K := ℂ) (f := F))
    unfold F
    rw [phase_form, Complex.norm_real, Real.norm_eq_abs]
    rw [pr_expect] at ha
    rw [show η^3/64 = η/4 * (η^2/16) by ring]
    apply le_trans (mul_le_mul_of_nonneg_right ha (by positivity))
    rw [expect_mul]
    apply le_trans _ (le_abs_self _)
    refine expect_le_expect fun a _ => ?_
    by_cases he : A a
    · simpa [he] using hm a he
    · simp [he]
  apply le_trans (pow_le_pow_left₀ (by positivity) h _)
  apply le_trans (expect_power (fun y => ‖F y‖) (fun _ => norm_nonneg _) (by positivity))
  refine expect_le_expect fun y _ => ?_
  rw [pow_mul]
  have hb : ‖F y‖^(2^(2^d)) ≤ U k (graphPhase A ξ y) :=
    (graph_bound (graphPhase_bound _ _ _) (shiftedPair_bound d hf y)).trans (U_mono hd _)
  have hu : ‖F y‖ ≤ 1 := (le_of_pow_le_pow_left₀ (show (2:ℕ)^(2^d) ≠ 0 by positivity)
    (by norm_num : (0:ℝ) ≤ 1) (by
      rw [one_pow]; exact hb.trans (U_one_bound _ (graphPhase_bound _ _ _))))
  apply pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _)
  exact (pow_le_pow_of_le_one (norm_nonneg _) hu
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega : d ≤ k-1)))).trans hb

#print axioms graph_mod
#print axioms graph_orthogonality
end Cyclic.Orders.Fibre
end
