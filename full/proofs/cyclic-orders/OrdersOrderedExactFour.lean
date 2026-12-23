import OrdersOrderedExactFourEvaluate
import OrdersOrderedExactFourFrequency

/-! Slope enlargement after halving. The input is only a cover of the
common error sumset. There is no additional restriction on either
set of labels. All new character lifts are centered, and the integer
coefficients of those new positions are bounded by the radix itself. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

variable {p n t r d A C : ℕ}

open SlopeProof

theorem slope_digits (A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ R : ℕ,
      ∀ {p r : ℕ} [Fact (Nat.Prime p)], R ≤ p →
      ∀ (χ : Fin r → ZMod p) (B : Set (Slope χ)),
        r ≤ A*t^8 → 0 ∈ B →
        HalvingCover (sums (2^(t^9)) B) (sums (2^(A*t^9)) (slopeCell χ 2)) (A*t^17) →
        ∃ d ≤ C*t^8, ∃ δ : Fin d → ZMod p, ∀ v, slopeMk χ v ∈ B →
          ∃ (z : Fin r → ℤ) (u : Fin d → ℤ), (∀ i, |v i-(z i:ℝ)| ≤ 1) ∧
            (∀ j, (u j).natAbs ≤ 2^(t^9)) ∧ freq χ z = freq δ u := by
  obtain ⟨C,hC,h⟩ := frequencies (A+(A+4)*A) (by omega)
  refine ⟨C,hC,fun t ht => ?_⟩
  obtain ⟨R,hR⟩ := h t ht
  refine ⟨R,?_⟩
  intro p r _ hp χ B hr hB hcov
  obtain ⟨d,hd,δ,hδ⟩ := hR hp (rounded χ B) (rounded_zero hB)
    (rounded_bits hA ht hr hcov)
  refine ⟨d,hd,δ,fun v hv => ?_⟩
  have hmem : freq χ (floorVec v) ∈ rounded χ B :=
    mem_filter.mpr ⟨mem_univ _,floorVec v,v,rfl,hv,floor_close v⟩
  obtain ⟨u,hu,he⟩ := hδ _ hmem
  exact ⟨floorVec v,u,floor_close v,hu,by simp only [zsmul_eq_mul] at he; exact he⟩

theorem slope_expansion : SlopeExpansion := by
  intro A hA
  obtain ⟨C,hC,h⟩ := slope_digits A hA
  refine ⟨A+3*C,by omega,fun t ht => ?_⟩
  obtain ⟨R,hR⟩ := h t ht
  refine ⟨R,?_⟩
  intro p r _ hp Y χ B hy hχ hB hcov
  obtain ⟨d,hd,δ,hδ⟩ := hR hp χ B hy.size hB.1 hcov
  refine ⟨d,fun x => Fin.append (Y x) (centered δ x),
    SlopeProof.append hy δ (by rw [add_mul,mul_assoc];omega),
    fun _ _ => Fin.append_left _ _ _,fun v hv => ?_⟩
  obtain ⟨z,u,hz,hu,he⟩ := hδ v hv
  refine ⟨Fin.append (v-realVec r z) (realVec d u),?_,evaluate hχ δ v z u he⟩
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  cases i using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    exact (hz i).trans (one_le_pow₀ (by norm_num))
  | right i =>
    rw [Fin.append_right]
    change |(u i:ℝ)| ≤ _
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast (hu i).trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_mul_of_pos_left _ (show 0 < A+3*C by omega)))

#check slope_digits
#print axioms slope_digits
#check slope_expansion
#print axioms slope_expansion
end Cyclic.Orders.NearFour.Exact
end
