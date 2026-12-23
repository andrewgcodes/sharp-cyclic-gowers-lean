import SharpControlModeLaw

/-! The kernel, written independently of the chosen rational basis.
Its stability under conjugation uses the full obstruction, not just its
restriction to pairs of passive directions. -/
noncomputable section
namespace Cyclic.Sharp.Vertical.SparseChart
open Coord Transfer Finset Module
open scoped Matrix
set_option autoImplicit false
variable {d : ℕ} (G : Model d) (χ : Z (count G 3))
  (l₀ : MidFreq G) {W : Submodule ℚ (LabelQ G)} (β : Nil.FinBasis W)
  {T : Submodule ℝ (Horiz G)}

def K (W : Submodule ℚ (LabelQ G)) (T : Submodule ℝ (Horiz G)) (g : Vec d) : Prop :=
  part G 1 g ∈ T ∧ (∀ b ∈ W, realQ b ⬝ᵥ middle G g = 0) ∧
  pairing l₀ (middle G g) + pairing χ (part G 3 g) - q G χ (part G 1 g) = 0

lemma annihilates {y : Middle G} (hb : ∀ i, testRow (β i).val y = 0) :
    ∀ b ∈ W, realQ b ⬝ᵥ y = 0 := by
  intro b h
  let f : LabelQ G →ₗ[ℚ] ℝ :=
    { toFun := fun a => realQ a ⬝ᵥ y
      map_add' := by
        intro a c
        simp [realQ,dotProduct,add_mul,sum_add_distrib]
      map_smul' := by
        intro a c
        simp [realQ,dotProduct,Rat.smul_def,mul_sum,mul_assoc] }
  have he := congrArg (f.comp W.subtype) (β.sum_repr (⟨b,h⟩ : W))
  rw [map_sum] at he
  have h0 (i) : (f.comp W.subtype) (β i) = 0 := hb i
  simpa only [map_smul,h0,smul_zero,sum_const_zero] using! he.symm

lemma center_iff (g : Vec d) :
    center G χ l₀ β g = 0 ↔ (∀ b ∈ W, realQ b ⬝ᵥ middle G g = 0) ∧
      pairing l₀ (middle G g) + pairing χ (part G 3 g) - q G χ (part G 1 g) = 0 := by
  constructor
  · intro h
    exact ⟨annihilates G β (fun i => congrFun h (some i)),congrFun h none⟩
  rintro ⟨h,h'⟩
  funext i
  cases i with
  | none => exact h'
  | some j => exact h _ (β j).property

lemma annihilates_action {y : Middle G} (hi : (Mrat G χ).range ≤ W)
    (h : ∀ b ∈ W, realQ b ⬝ᵥ y = 0) (u : Horiz G) :
    pairing χ (D G u y) = 0 := by
  have ha (i) : pairing χ (D G (axis i 1) y) = 0 := by
    let z : VecQ (count G 1) := Pi.single i 1
    have he : realQ z = axis i 1 := by ext j;by_cases hji : j=i <;> simp [realQ,z,axis,hji]
    have hh := h _ (hi (LinearMap.mem_range_self (Mrat G χ) z))
    rwa [Mrat_real,M_pair_real,he] at hh
  rw [← action_apply]
  conv_lhs => rw [← unit_expansion u]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,action_apply,ha,
    smul_zero,sum_const_zero]

theorem stable (hR : Radical G χ W T)
    (ho : ∀ t ∈ T, ∀ h, obstruction G χ l₀ h t = 0)
    {g : Vec d} (ht : part G 1 g ∈ T) (hv : center G χ l₀ β g = 0)
    (h : Horiz G) : center G χ l₀ β (G.mul (G.inv (s G h)) (G.mul g (s G h))) = 0 := by
  obtain ⟨hb,hc⟩ := (center_iff G χ l₀ β g).mp hv
  rw [center_iff G χ l₀ β,middle_conj]
  constructor
  · intro b hβ
    rw [dotProduct_sub,hb _ hβ,hR.vanish _ ht b hβ h,sub_zero]
  have he := annihilates_action G χ hR.contains hb h
  have hh := ho _ ht h
  rw [obstruction_apply,← R_even G χ hR ht,R] at hh
  rw [middle,← Dlinear_apply,map_sub,map_smul,map_sub,map_smul,Dlinear_apply,Dlinear_apply,
    smul_eq_mul] at he
  rw [conj_section,part_one,part_three,map_sub,map_sub,map_sub,map_add]
  unfold A H at hh
  linarith only [hh,he,hc]

#print axioms center_iff
#print axioms annihilates_action
#print axioms stable
end Cyclic.Sharp.Vertical.SparseChart
