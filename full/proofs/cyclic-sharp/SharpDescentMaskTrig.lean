import SharpDescentMaskChar

/-! Expansion of a mixed four-cube of finite trigonometric polynomials.
Each vertex may have its own support, coefficients and shifts. -/
noncomputable section
namespace Cyclic.Sharp.Vertical
open MeasureTheory UnitAddTorus Finset
open scoped Classical ComplexConjugate
set_option autoImplicit false

variable {k d : ℕ}

abbrev Labels (k d : ℕ) := {q : Vtx → Z d // Survives k q}
def tuples (k : ℕ) (S : Vtx → Finset (Z d)) : Finset (Labels k d) :=
  (Fintype.piFinset S).subtype (Survives k)

def field (S : Vtx → Finset (Z d)) (c : Vtx → Poly d) :=
  fun w => trig (S w) (c w)

lemma mask_expand (S : Vtx → Finset (Z d)) (c : Vtx → Poly d) (h : Mask k d) :
    weight (fun w => field S c w (mask h w)) =
      ∑ q ∈ Fintype.piFinset S, weight (fun w => c w (q w)) *
        weight (fun w => mFourier (q w) (mask h w)) := by
  have ht (w : Vtx) : Gowers.twist w.card (field S c w (mask h w)) =
      ∑ j ∈ S w, Gowers.twist w.card (c w j * mFourier j (mask h w)) := by
    unfold Gowers.twist field trig
    split <;> simp
  simp only [weight,ht]
  rw [prod_univ_sum]
  apply sum_congr rfl
  intro q _
  simp only [Gowers.twist_mul,prod_mul_distrib]

lemma mask_mono_continuous (q : Vtx → Z d) :
    Continuous (fun h : Mask k d => weight (fun w => mFourier (q w) (mask h w))) := by
  simp only [mask_product]
  exact continuous_finsetProd _ fun j _ => (mFourier _).continuous.comp (continuous_apply j)

theorem finite_expansion (k : ℕ) (S : Vtx → Finset (Z d)) (c : Vtx → Poly d) :
    maskIntegral k (field S c) =
      ∑ q ∈ Fintype.piFinset S with Survives k q, weight (fun w => c w (q w)) := by
  simp only [maskIntegral,mask_expand]
  rw [integral_finsetSum]
  · rw [sum_filter]
    apply sum_congr rfl
    intro q _
    rw [integral_const_mul]
    change _ * monoIntegral k q = _
    rw [mono_integral]
    split <;> simp
  · intro q _
    exact (continuous_const.mul (mask_mono_continuous q)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem finite_three (S : Vtx → Finset (Z d)) (c : Vtx → Poly d) :
    maskIntegral 3 (field S c) =
      ∑ q ∈ Fintype.piFinset S with ∀ w, q w = q univ, weight (fun w => c w (q w)) := by
  simp only [finite_expansion,survives_three]

theorem finite_two (S : Vtx → Finset (Z d)) (c : Vtx → Poly d) :
    maskIntegral 2 (field S c) =
      ∑ q ∈ Fintype.piFinset S with Gowers.Affine q, weight (fun w => c w (q w)) := by
  simp only [finite_expansion,survives_two]

lemma trig_outside (S : Finset (Z d)) (c : Poly d) {i : Z d} (hi : i ∉ S) :
    mFourierCoeff (trig S c) i = 0 := by
  have h : trig (insert i S) (fun j => if j=i then 0 else c j) = trig S c := by
    funext x
    rw [trig,sum_insert hi,if_pos rfl,zero_mul,zero_add,trig]
    apply sum_congr rfl
    intro j hj
    rw [if_neg (by rintro rfl; exact hi hj)]
  rw [← h,trig_coeff _ _ (mem_insert_self _ _),if_pos rfl]

lemma mode_zero (S : Vtx → Finset (Z d)) (c : Vtx → Poly d) (q : Labels k d)
    (hq : q ∉ tuples k S) : modes (field S c) q.val = 0 := by
  rw [tuples,mem_subtype,Fintype.mem_piFinset] at hq
  push Not at hq
  obtain ⟨w,hw⟩ := hq
  unfold modes weight
  apply prod_eq_zero (mem_univ w)
  simp only [field,trig_outside _ _ hw,Gowers.twist_zero]

theorem finite_complete (S : Vtx → Finset (Z d)) (c : Vtx → Poly d)
    (U : Finset (Labels k d)) (hU : tuples k S ⊆ U) :
    ∑ q ∈ U, modes (field S c) q.val = maskIntegral k (field S c) := by
  rw [← sum_subset hU (fun q _ hq => mode_zero S c q hq),finite_expansion,
    ← sum_subtype_eq_sum_filter]
  apply sum_congr rfl
  intro q hq
  have he := Fintype.mem_piFinset.mp (mem_subtype.mp hq)
  unfold modes weight
  apply prod_congr rfl
  intro w _
  simp only [field,trig_coeff _ _ (he w)]

#print axioms finite_three
#print axioms finite_two
#print axioms finite_complete

end Cyclic.Sharp.Vertical
