import SharpDescentMaskTrig

/-! Cauchy--Schwarz on two complementary determining sets of the
surviving tuple. This gives uniform absolute bounds, including for
arbitrary finite partial sums of the Fourier expansion. -/
noncomputable section
namespace Cyclic.Sharp.Vertical
open MeasureTheory UnitAddTorus Finset
open scoped Classical
set_option autoImplicit false

variable {k d : ℕ}

def low : Finset Vtx := univ.filter (fun v : Vtx => v.card ≤ 1)

def restrictLabels (S : Finset Vtx) (q : Labels k d) (w : S) : Z d := q.val w.val

lemma lower_survives (hk : 2 ≤ k) (q : Labels k d) : Survives 2 q.val :=
  fun s hs => q.property s (hs.trans hk)

theorem low_injective (hk : 2 ≤ k) : Function.Injective (restrictLabels (d := d) (k := k) low) := by
  intro q q' he
  have hb : q.val ∅ = q'.val ∅ := congrFun he ⟨∅,by simp [low]⟩
  have hi (i : Fin 4) : q.val {i} = q'.val {i} := congrFun he ⟨{i},by simp [low]⟩
  have ha := (survives_two.mp (lower_survives hk q)).recover
  have ha' := (survives_two.mp (lower_survives hk q')).recover
  apply Subtype.ext
  rw [← ha,← ha']
  simp only [hb,hi]

theorem high_injective (hk : 2 ≤ k) :
    Function.Injective (restrictLabels (d := d) (k := k) lowᶜ) := by
  intro q q' he
  apply Subtype.ext
  apply high_unique (lower_survives hk q) (lower_survives hk q')
  intro w hw
  exact congrFun he ⟨w,by simp [low]; omega⟩

lemma side_sq (S : Finset Vtx) (hi : Function.Injective (restrictLabels (d := d) (k := k) S))
    (U : Finset (Labels k d)) (a : Vtx → Z d → ℝ) (b : Vtx → ℝ)
    (hb : ∀ w (T : Finset (Z d)), ∑ m ∈ T, (a w m)^2 ≤ (b w)^2) :
    ∑ q ∈ U, (∏ w ∈ S, a w (q.val w))^2 ≤ (∏ w ∈ S, b w)^2 := by
  let F := restrictLabels (d := d) (k := k) S
  let T (w : S) := U.image (fun q => q.val w.val)
  let u (p : S → Z d) := ∏ w : S, (a w.val (p w))^2
  have he : ∑ q ∈ U, (∏ w ∈ S, a w (q.val w))^2 = ∑ p ∈ U.image F, u p := by
    rw [sum_image hi.injOn]
    apply sum_congr rfl
    intro q _
    rw [← prod_pow,← prod_attach]
    rfl
  have hs : U.image F ⊆ Fintype.piFinset T := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact Fintype.mem_piFinset.mpr (fun w => mem_image_of_mem _ hq)
  rw [he]
  apply le_trans (sum_le_sum_of_subset_of_nonneg hs
    (fun p _ _ => prod_nonneg (fun _ _ => sq_nonneg _)))
  unfold u
  rw [← prod_univ_sum T (fun w m => (a w.val m)^2),← prod_pow,← prod_attach S]
  exact prod_le_prod (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))
    (fun w _ => hb w.val _)

theorem product_estimate (hk : 2 ≤ k) (U : Finset (Labels k d))
    (a : Vtx → Z d → ℝ) (b : Vtx → ℝ) (hb₀ : ∀ w, 0 ≤ b w)
    (hb : ∀ w (T : Finset (Z d)), ∑ m ∈ T, (a w m)^2 ≤ (b w)^2) :
    ∑ q ∈ U, ∏ w, a w (q.val w) ≤ ∏ w, b w := by
  let side := fun (S : Finset Vtx) (q : Labels k d) => ∏ w ∈ S, a w (q.val w)
  have h₁ := side_sq low (low_injective hk) U a b hb
  have h₂ := side_sq lowᶜ (high_injective hk) U a b hb
  have h₃ := Real.sum_mul_le_sqrt_mul_sqrt U (side low) (side lowᶜ)
  have he : (∑ q ∈ U, ∏ w, a w (q.val w)) = ∑ q ∈ U, side low q * side lowᶜ q :=
    sum_congr rfl (fun q _ => (prod_mul_prod_compl low (fun w => a w (q.val w))).symm)
  rw [he,← prod_mul_prod_compl low b]
  apply h₃.trans
  apply mul_le_mul _ _ (Real.sqrt_nonneg _) (prod_nonneg fun w _ => hb₀ w)
  · exact Real.sqrt_le_iff.mpr ⟨prod_nonneg (fun w _ => hb₀ w),h₁⟩
  · exact Real.sqrt_le_iff.mpr ⟨prod_nonneg (fun w _ => hb₀ w),h₂⟩

theorem modes_bound (hk : 2 ≤ k) (U : Finset (Labels k d))
    (f : Vtx → Torus d → ℂ) (b : Vtx → ℝ) (hb₀ : ∀ w, 0 ≤ b w)
    (hb : ∀ w (T : Finset (Z d)), mass (mFourierCoeff (f w)) T ≤ (b w)^2) :
    ∑ q ∈ U, ‖modes f q.val‖ ≤ ∏ w, b w := by
  simp only [modes,weight,norm_prod,Gowers.norm_twist]
  exact product_estimate hk U (fun w m => ‖mFourierCoeff (f w) m‖) b hb₀ hb

#print axioms low_injective
#print axioms high_injective
#print axioms modes_bound

end Cyclic.Sharp.Vertical
