import OrdersCoefficientsDenominator
import ShortLiftQuotient

/-! The integer projection is selected from the short discrepancy vectors.
Arbitrary readout columns never occur as entries of the pivot matrix. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Denom Matrix
open scoped Classical BigOperators
set_option autoImplicit false

variable {H V W ι : Type} [AddCommGroup V] [Module ℚ V]
variable {k d a b c e t : ℕ}

lemma coords_mono {v : Fin d → ℚ} (h : Coords a b v) (ha : a ≤ c) (hb : b ≤ e) :
    Coords c e v := by
  obtain ⟨⟨D,hD,hd,hv⟩,hx⟩ := h
  exact ⟨⟨D,hD,hd.trans (Nat.pow_le_pow_right (by decide) ha),hv⟩,
    fun i => (hx i).trans (pow_le_pow_right₀ (by norm_num) hb)⟩

lemma coords_neg {v : Fin d → ℚ} (h : Coords a b v) : Coords a b (-v) := by
  simpa only [Coords,Pi.neg_apply,Rat.neg_den,abs_neg] using h

lemma coords_sum (s : Finset ι) (f : ι → Fin d → ℚ) (hf : ∀ i, Coords b b (f i)) :
    Coords (s.card*b) (s.card*(b+1)) (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp only [card_empty,zero_mul,sum_empty]; exact Coords.zero _ _
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,sum_insert hi,add_comm]
    convert ih.sub (coords_neg (hf i)) using 1
    · ring
    · ring
    · rw [sub_neg_eq_add,add_comm]

lemma coords_alt (f : Word k → Fin d → ℚ) (hf : ∀ i, Coords b b (f i)) :
    Coords (2^k*b) (2^k*(b+1)) (alt f) := by
  have hc : (univ : Finset (Word k)).card = 2^k := by
    rw [card_univ,Fintype.card_finset,Fintype.card_fin]
  rw [← hc]
  apply coords_sum
  intro i
  rcases neg_one_pow_eq_or ℤ i.card with h|h
  · rw [h,one_smul]; exact hf i
  · rw [h,neg_one_smul]; exact coords_neg (hf i)

def rowBudget (k d b : ℕ) := (2^k+1)*(b+1)+d+2

lemma row_le : b ≤ rowBudget k d b ∧ d ≤ rowBudget k d b ∧ 2 ≤ rowBudget k d b := by
  unfold rowBudget
  rw [add_mul,one_mul]
  omega

lemma integer_row (v : Word k → Fin d → ℚ) (hv : ∀ i, Coords b b (v i))
    (z : Fin d → ℤ) (hz : ∀ j, (z j).natAbs ≤ 2^b) :
    ∃ u : Fin d → ℤ, (∀ j, (u j).natAbs ≤ 2^(rowBits (rowBudget k d b))) ∧
      ∃ r : ℚ, r ≠ 0 ∧ Short.rat u = r • (alt v - Short.rat z) := by
  obtain ⟨⟨D,hD,hd,hdiv⟩,ha⟩ := (coords_alt v hv).sub (Coords.int hz)
  obtain ⟨u,hu,he⟩ := clear_vector hd ha hdiv
  refine ⟨u,fun j => (hu j).trans (Nat.pow_le_pow_right (by decide) ?_),D,by positivity,he.symm⟩
  unfold rowBits rowBudget
  rw [add_mul,one_mul,mul_add (2^k) b,mul_one]
  have hpow : 0 ≤ (2:ℕ)^k := Nat.zero_le _
  omega

theorem metric_project (B : Balls V) (hB : Short.Lift.Stable B)
    (U : (Fin d → ℚ) →ₗ[ℚ] V) (v : ι → Word k → Fin d → ℚ)
    (hv : ∀ u i, Coords b b (v u i))
    (h : ∀ u, ∃ z : Fin d → ℤ, (∀ j, (z j).natAbs ≤ 2^b) ∧
      B.near t (U (alt (v u)) - U (Short.rat z))) :
    ∃ (π : (Fin d → ℚ) →ₗ[ℚ] (Fin d → ℚ)) (D : ℕ), 0 < D ∧
      D ≤ 2^((rowBits (rowBudget k d b))^5) ∧
      (∀ x, Coords b b x → Coords (rowBudget k d b) (projectedBits (rowBudget k d b)) (π x)) ∧
      (∀ x, B.near (d*t) (U x - (D:ℚ)⁻¹ • U (π x))) ∧
      ∀ u j, ∃ z : ℤ, alt (fun i => π (v u i)) j = z := by
  choose z hz he using h
  choose A hA hr using fun u => integer_row (v u) (hv u) (z u) (hz u)
  obtain ⟨p⟩ := Short.exists_pivot A hA
  have hcost (u) : B.near t (U (Short.rat (A u))) := by
    obtain ⟨r,_,hr⟩ := hr u
    rw [hr,map_smul,map_sub]
    exact hB _ (he u)
  obtain ⟨hb,hd,h2⟩ := row_le (k := k) (d := d) (b := b)
  refine ⟨act p.proj,p.D,p.D_pos,?_,fun x hx => project_coords p hd (coords_mono hx hb hb),?_,?_⟩
  · refine p.D_le.trans (Short.height_le_bound.trans (Short.bound_le ?_ ?_ le_rfl))
    · unfold rowBits; omega
    · unfold rowBits; omega
  · intro x
    have hx := Short.Lift.span_cost B hB _ p U hcost _ (p.residual_mem x)
    rw [map_sub,Short.Pivot.project,LinearMap.smul_apply,map_smul] at hx
    exact hx
  · intro u j
    have hk : act p.proj (Short.rat (A u)) = 0 := by
      rw [act_rat,p.proj_kills]
      ext
      simp [Short.rat]
    obtain ⟨r,hr',hr⟩ := hr u
    rw [hr,map_smul,smul_eq_zero,or_iff_right hr',map_sub,sub_eq_zero,act_rat] at hk
    simp only [alt,map_sum,map_zsmul] at hk
    exact ⟨(p.proj *ᵥ z u) j,congrFun hk j⟩

#print axioms integer_row
#print axioms metric_project
end Cyclic.Orders.Coefficients
end
