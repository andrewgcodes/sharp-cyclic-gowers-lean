import GowersSlotCover
import GowersNorm
import GowersShift

/-!
The graph estimate for a prescribed choice of frequencies, prior to
orthogonality. This works for all dimensions and all finite abelian groups.
-/
noncomputable section
open Finset
open scoped BigOperators ComplexConjugate
namespace Cyclic.Gowers
set_option autoImplicit false

variable {H : Type} [AddCommGroup H] [Fintype H] {d : ℕ}


theorem product_expect {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    (F : α → β → ℂ) :
    (∏ i, 𝔼 x, F i x) = 𝔼 v : α → β, ∏ i, F i (v i) := by
  simp only [Fintype.expect_eq_sum_div_card, prod_div_distrib, Fintype.prod_sum,
    prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]

theorem form_expand (R : Args d H → ℂ) (G : Slots d → Slots d → H → ℂ) :
    form R (fun θ => replaceAt R (G θ) θ) =
    𝔼 z : SlotSpace d H, R z.1 * ∏ θ, slotValue R G θ z := by
  rw [form, expect_prod]
  refine expect_congr rfl fun a _ => ?_
  rw [expect_prod]
  refine expect_congr rfl fun x _ => ?_
  unfold replaceAt
  rw [product_expect, mul_expect]
  rfl

theorem slot_cube (R : Args d H → ℂ) (h : Fin (d+1) → Args d H) :
    (𝔼 z : SlotSpace d H, cube (fun _ y => R y.1) (fun i => slotMoves i (h i)) z)
      = 𝔼 a, cube (fun _ => R) h a := by
  simp only [expect_prod, cube, vertex, Prod.fst_add, Prod.fst_sum, slotMoves_fst,
    Fintype.expect_const]

theorem graph_bound {R : Args d H → ℂ} {g : Slots d → H → ℂ} (hR : Bdd R) (hg : SlotsBdd g) :
    ‖form R g‖^(2^(2^d)) ≤ U (d+1) R := by
  obtain ⟨G,hG,he⟩ := slots_all hR hg
  rw [form_expand] at he
  apply he.trans
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (U_nonneg _ _)
    (show (2:ℕ)^(d+1) ≠ 0 by positivity)).mp
  rw [U_pow_norm]
  have hc := Covered.prod univ (slotValue R G) (fun θ _ => slotCovered hR hG θ)
  have hu := hc.bound (fun z => R z.1)
  simp only [slot_cube] at hu
  exact hu

variable {p : ℕ} [NeZero p]

def faceFn (f : H → ℝ) (a : Args d H) (x : H) := ∏ w, f (vertex a x w)

def freqMass (f : ZMod p → ℝ) (a : Args d (ZMod p)) (ξ : ZMod p) :=
  spectrum (faceFn f a) ξ

def graphPhase (A : H → Prop) (ξ : H → ZMod p) (y : ZMod p) (a : H) : ℂ :=
  open scoped Classical in if A a then conj (chi (ξ a) y) else 0

def shiftedPair (d : ℕ) (f : H → ℝ) (y : H) : Slots d → H → ℂ :=
  fun _ x => ↑(f x * f (x+y))

omit [Fintype H] [AddCommGroup H] in
theorem graphPhase_bound (A : H → Prop) (ξ : H → ZMod p) (y : ZMod p) :
    Bdd (graphPhase A ξ y) := by
  intro a
  unfold graphPhase
  split <;> simp

omit [Fintype H] in
theorem shiftedPair_bound (d : ℕ) {f : H → ℝ} (hf : ∀ x, |f x| ≤ 1) (y : H) :
    SlotsBdd (shiftedPair d f y) := by
  intro w x
  rw [shiftedPair, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  exact mul_le_one₀ (hf _) (abs_nonneg _) (hf _)

theorem pair_mean (f : H → ℝ) (a : Args d H) (y : H) :
    (𝔼 x, ∏ w, shiftedPair d f y w (x + dot w a)) =
    ↑(autocorrR (faceFn f a) y) := by
  rw [autocorrR, Complex.ofReal_expect]
  refine expect_congr rfl fun x _ => ?_
  have he (w : Slots d) : x + dot w a + y = vertex a (x+y) w := by unfold dot vertex; abel
  simp only [shiftedPair, ← Complex.ofReal_prod, prod_mul_distrib, he]
  rfl

open scoped Classical

theorem phase_form (f : ZMod p → ℝ) (A : Args d (ZMod p) → Prop) (ξ : Args d (ZMod p) → ZMod p) :
    (𝔼 y, form (graphPhase A ξ y) (shiftedPair d f y)) =
    ↑(𝔼 a, if A a then freqMass f a (ξ a) else 0) := by
  rw [Complex.ofReal_expect]
  unfold form
  simp only [← mul_expect, pair_mean]
  rw [expect_comm]
  refine expect_congr rfl fun a _ => ?_
  by_cases ha : A a
  · simp only [graphPhase, ha, if_true, freqMass, mul_comm (conj _)]
    exact hat_autocorrR _ _
  · simp [graphPhase, ha]

theorem freqMass_bound {f : ZMod p → ℝ} (hf : ∀ x, |f x| ≤ 1) (a : Args d (ZMod p)) :
    (∑ ξ, freqMass f a ξ) ≤ 1 := by
  apply spectrum_le_one
  intro x
  rw [faceFn, abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) fun _ _ => hf _

theorem freqMass_S (f : ZMod p → ℝ) (a : Args d (ZMod p)) (ξ : ZMod p) :
    hat (fun y => ↑(S f (Fin.cons y a))) ξ = ↑(freqMass f a ξ) := by
  simp only [S_cons]
  exact hat_autocorrR (faceFn f a) _

theorem graph_U3 {f : ZMod p → ℝ} (hf : ∀ x, |f x| ≤ 1) (hd : d ≤ 2)
    {A : Args d (ZMod p) → Prop} {ξ : Args d (ZMod p) → ZMod p}
    {η : ℝ} (hη : 0 ≤ η) (ha : η ≤ 𝔼 a, if A a then (1:ℝ) else 0)
    (hm : ∀ a, A a → η ≤ freqMass f a (ξ a)) :
    (η^2)^(2^(2^d)*8) ≤ 𝔼 y, U 3 (graphPhase A ξ y)^8 := by
  let F := fun y => form (graphPhase A ξ y) (shiftedPair d f y)
  have h : η^2 ≤ 𝔼 y, ‖F y‖ := by
    apply le_trans _ (RCLike.norm_expect_le (K := ℂ) (f := F))
    unfold F
    rw [phase_form, Complex.norm_real, Real.norm_eq_abs, sq]
    apply le_trans (mul_le_mul_of_nonneg_left ha hη)
    rw [mul_expect]
    apply le_trans _ (le_abs_self _)
    refine expect_le_expect fun a _ => ?_
    by_cases he : A a
    · simpa [he] using hm a he
    · simp [he]
  apply le_trans (pow_le_pow_left₀ (sq_nonneg _) h _)
  apply le_trans (expect_power (fun y => ‖F y‖) (fun _ => norm_nonneg _) (by positivity))
  refine expect_le_expect fun y _ => ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _)
    ((graph_bound (graphPhase_bound _ _ _) (shiftedPair_bound d hf y)).trans
    (U_mono (show d+1 ≤ 3 by omega) _)) _

#print axioms graph_bound
#print axioms graph_U3
end Cyclic.Gowers
