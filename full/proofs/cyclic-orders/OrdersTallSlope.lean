import OrdersTallFrequencies

/-! The common enlarged family of centered characters
works for every member of the set, with no bound on the
incoming representative. -/
noncomputable section
namespace Cyclic.Orders.Joint.Tall
open Finset
open NearFour (Vec Lifts Freiman Separate BiAffine)
open NearFour.Exact
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
open NearFour.Exact.SlopeProof
open U3.Denom
open U3.Predict (InBox)
variable [Scale] {p n t r d A C : ℕ}


open NearFour
def SlopeExpansion : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ R : ℕ,
    ∀ {p r : ℕ} [Fact (Nat.Prime p)], R ≤ p →
    ∀ (Y : ZMod p → Vec r) (χ : Fin r → ZMod p) (B : Set (Slope χ)),
      Lifts (A*t^labelExp) Y → (∀ i x, ∃ m : ℤ, Y x i = ((χ i*x).val:ℝ)/p + m) →
      SymmZero B →
      HalvingCover (sums (2^(t^wordExp)) B) (sums (2^(A*t^wordExp)) (slopeCell χ 2)) (A*t^entropyExp) →
      ∃ (d : ℕ) (Y₁ : ZMod p → Vec (r+d)), Lifts (C*t^labelExp) Y₁ ∧
        (∀ x i, Y₁ x (i.castAdd d) = Y x i) ∧
        ∀ v, slopeMk χ v ∈ B → ∃ w : Vec (r+d), ‖w‖ ≤ (2:ℝ)^(C*t^wordExp) ∧
          ∀ x β, Realizes Y₁ x β → ∃ m : ℤ,
            (∑ i : Fin r, v i * β (i.castAdd d)) - (∑ i, w i * β i) = m

theorem rounded_cost [NeZero p] (hA : 1 ≤ A) (ht : 2 ≤ t)
    {χ : Fin r → ZMod p} (hr : r ≤ A*t^labelExp) {B : Set (Slope χ)}
    (h : HalvingCover (sums (2^(t^wordExp)) B) (sums (2^(A*t^wordExp)) (slopeCell χ 2)) (A*t^entropyExp)) :
    ((2^(t^wordExp) : ℕ) • rounded χ B).card ≤ 2^((A+(A+4)*A)*t^entropyExp) := by
  have hk : 2^(t^wordExp) ≤ (2:ℕ)^(A*t^wordExp) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ hA)
  have hu : 2*(2^(t^wordExp)+2^(A*t^wordExp)*2)+3 ≤ (2:ℕ)^((A+4)*t^wordExp) := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show A*t^wordExp+4 ≤ (A+4)*t^wordExp by
        rw [add_mul]; have := Nat.one_le_pow wordExp t (by omega);omega))
    rw [pow_add (2:ℕ) (A*t^wordExp) 4]
    have h' : 1 ≤ (2:ℕ)^(A*t^wordExp) := Nat.one_le_two_pow
    omega
  apply (rounded_count h).trans
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu r)).trans
  rw [← pow_mul,← pow_add,add_mul A ((A+4)*A)]
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.add_le_add_left (show (A+4)*t^wordExp*r ≤ (A+4)*A*t^entropyExp from
    (Nat.mul_le_mul_left _ hr).trans_eq (by rw [show t^entropyExp=t^labelExp*t^wordExp from pow_add ..];ring)) _

#print axioms rounded_cost

theorem slope_digits (A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ R : ℕ,
      ∀ {p r : ℕ} [Fact (Nat.Prime p)], R ≤ p →
      ∀ (χ : Fin r → ZMod p) (B : Set (Slope χ)),
        r ≤ A*t^labelExp → 0 ∈ B →
        HalvingCover (sums (2^(t^wordExp)) B) (sums (2^(A*t^wordExp)) (slopeCell χ 2)) (A*t^entropyExp) →
        ∃ d ≤ C*t^labelExp, ∃ δ : Fin d → ZMod p, ∀ v, slopeMk χ v ∈ B →
          ∃ (z : Fin r → ℤ) (u : Fin d → ℤ), (∀ i, |v i-(z i:ℝ)| ≤ 1) ∧
            (∀ j, (u j).natAbs ≤ 2^(t^wordExp)) ∧ freq χ z = freq δ u := by
  obtain ⟨C,hC,h⟩ := cover_frequencies (A+(A+4)*A) (by omega)
  refine ⟨C,hC,fun t ht => ?_⟩
  obtain ⟨R,hR⟩ := h t ht
  refine ⟨R,?_⟩
  intro p r _ hp χ B hr hB hcov
  obtain ⟨d,hd,δ,hδ⟩ := hR hp (rounded χ B) (rounded_zero hB)
    (rounded_cost hA ht hr hcov)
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

end Cyclic.Orders.Joint.Tall
end
