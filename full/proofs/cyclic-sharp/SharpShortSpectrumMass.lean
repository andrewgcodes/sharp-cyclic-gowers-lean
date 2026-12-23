import SharpShortSelectDefs
import SharpGowersRadicalDefs

/-! The mass above two fixed torus shifts is at most one. The two free
labels translate independently even in the presence of the carry.
Only the fourth amplitude is discarded. -/
noncomputable section
namespace Cyclic.Sharp.Lifted
open MeasureTheory Finset
open scoped Classical ENNReal Matrix ComplexConjugate
set_option autoImplicit false
variable {d m t n : ℕ} {M : Mat d m} {P : Z d → Cover d m → ℝ}
    {Q : Cover d m → ℂ} {v : Torus t → Cover d m}

def density (M : Mat d m) (Q : Cover d m → ℂ) (x : Ext M) : ℝ := ‖value M Q x‖^2

lemma density_nonneg (M : Mat d m) (Q : Cover d m → ℂ) (x : Ext M) :
    0 ≤ density M Q x := sq_nonneg _

lemma Data.density_le (h : Data M P Q) (x : Ext M) : density M Q x ≤ 1 :=
  pow_le_one₀ (norm_nonneg _) (h.one _)

lemma FibreBound.translated (hf : FibreBound M Q) (x : Ext M) (a : Torus d) :
    Summable (fun l => density M Q (x + Ext.mk M a l)) ∧
      (∑' l, density M Q (x + Ext.mk M a l)) ≤ 1 := by
  let e := (Equiv.addLeft x.label).trans (Equiv.subRight (M *ᵥ Ext.carry x.base a))
  let g := fun l => density M Q (Ext.mk M (x.base+a) l)
  change Summable (g ∘ e) ∧ (∑' l, g (e l)) ≤ 1
  rw [e.summable_iff,e.tsum_eq]
  exact ⟨hf.sum _,hf.bound _⟩

lemma product_sum_le {I : Type} (f g : I → ℝ) (hf : Summable f) (hg : Summable g)
    (hf' : (∑' i, f i) ≤ 1) (hg' : (∑' i, g i) ≤ 1) (hp : 0 ≤ f) (hq : 0 ≤ g) :
    Summable (fun i : I × I => f i.1 * g i.2) ∧ (∑' i : I × I, f i.1 * g i.2) ≤ 1 := by
  have hs := hf.mul_of_nonneg hg hp hq
  refine ⟨hs, hs.tsum_prod.trans_le ?_⟩
  simp only [tsum_mul_left,tsum_mul_right]
  exact mul_le_one₀ hf' (tsum_nonneg hq) hg'

lemma FibreBound.translated_pair (hf : FibreBound M Q) (x : Ext M) (a : TorusPair d) :
    let F := fun l => density M Q (x+(Fibre.qa M a l).1) * density M Q (x+(Fibre.qa M a l).2)
    Summable F ∧ (∑' l, F l) ≤ 1 := by
  dsimp only [Fibre.qa]
  let b := fun (l : Z m) => density M Q (x + Ext.mk M (a 0) l)
  let c := fun (l : Z m) => density M Q (x + Ext.mk M (a 1) l)
  exact product_sum_le b c (hf.translated x (a 0)).1 (hf.translated x (a 1)).1
    (hf.translated x (a 0)).2 (hf.translated x (a 1)).2
    (fun l => density_nonneg M Q (x + Ext.mk M (a 0) l))
    (fun l => density_nonneg M Q (x + Ext.mk M (a 1) l))

def faceDensity (Q : Cover d m → ℂ) (q : Ext M × Ext M) (x : Ext M) :=
  ‖square Q q (Ext.sectionRep x)‖^2

lemma Data.faceDensity_eq (h : Data M P Q) (q : Ext M × Ext M) (x : Ext M) :
    faceDensity Q q x = density M Q x *
      (density M Q (x+q.1) * density M Q (x+q.2)) * density M Q (x+q.1+q.2) := by
  simp only [faceDensity,square,Gowers.delta,norm_mul,Complex.norm_conj,h.norm_lift,map_add,
    Ext.lift_sectionRep,density]
  ring

lemma Data.faceDensity_le (h : Data M P Q) (q : Ext M × Ext M) (x : Ext M) :
    faceDensity Q q x ≤ density M Q x *
      (density M Q (x+q.1) * density M Q (x+q.2)) := by
  rw [h.faceDensity_eq]
  exact mul_le_of_le_one_right (mul_nonneg (density_nonneg _ _ _)
    (mul_nonneg (density_nonneg _ _ _) (density_nonneg _ _ _))) (h.density_le _)

lemma Data.faceDensity_int (h : Data M P Q) (q : Ext M × Ext M) :
    Integrable (faceDensity Q q) (Ext.μ M) := by
  have hm : Measurable (density M Q) := h.value_meas.norm.pow_const 2
  have hme : Measurable (faceDensity Q q) := by
    simp_rw [funext (h.faceDensity_eq q)]
    exact (hm.mul ((hm.comp (measurable_id.add_const q.1)).mul
      (hm.comp (measurable_id.add_const q.2)))).mul
        (hm.comp ((measurable_id.add_const q.1).add_const q.2))
  apply h.integrable.mono' hme.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (show 0 ≤ faceDensity Q q x from sq_nonneg _)]
  exact (h.faceDensity_le _ _).trans (mul_le_of_le_one_right (density_nonneg _ _ _)
    (mul_le_one₀ (h.density_le _) (density_nonneg _ _ _) (h.density_le _)))

lemma Data.faceDensity_sum (h : Data M P Q) (hf : FibreBound M Q) (a : TorusPair d)
    (L : Finset (Z m × Z m)) (x : Ext M) :
    (∑ l ∈ L, faceDensity Q (Fibre.qa M a l) x) ≤ density M Q x := by
  obtain ⟨hs,ht⟩ := hf.translated_pair x a
  refine (sum_le_sum fun l _ => h.faceDensity_le (Fibre.qa M a l) x).trans ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right (density_nonneg _ _ _)
    ((hs.sum_le_tsum L (fun _ _ => mul_nonneg (density_nonneg _ _ _)
      (density_nonneg _ _ _))).trans ht)

theorem Data.mass_sum (h : Data M P Q) (hf : FibreBound M Q) (a : TorusPair d)
    (L : Finset (Z m × Z m)) :
    (∑ l ∈ L, ∫ x, faceDensity Q (Fibre.qa M a l) x ∂Ext.μ M) ≤ 1 := by
  rw [← integral_finsetSum _ (fun l _ => h.faceDensity_int (Fibre.qa M a l))]
  exact (integral_mono (integrable_finsetSum _ (fun l _ => h.faceDensity_int (Fibre.qa M a l)))
    h.integrable (h.faceDensity_sum hf a L)).trans h.mass

theorem Data.joint_mass_of_hasSum (h : Data M P Q) (hf : FibreBound M Q)
    (w : (Ext M × Ext M) → Z t → ℝ) (hp : ∀ q k, 0 ≤ w q k)
    (hw : ∀ q, HasSum (w q) (∫ x, faceDensity Q q x ∂Ext.μ M)) (a : TorusPair d) :
    Summable (fun i : (Z m × Z m) × Z t => w (Fibre.qa M a i.1) i.2) ∧
      (∑' i : (Z m × Z m) × Z t, w (Fibre.qa M a i.1) i.2) ≤ 1 := by
  let f := fun i : (Z m × Z m) × Z t => w (Fibre.qa M a i.1) i.2
  have he (l : Z m × Z m) :
      (∑' k, f (l,k)) = ∫ x, faceDensity Q (Fibre.qa M a l) x ∂Ext.μ M :=
    (hw (Fibre.qa M a l)).tsum_eq
  have hsum (L : Finset (Z m × Z m)) : (∑ l ∈ L, ∑' k, f (l,k)) ≤ 1 := by
    simp_rw [he]
    exact h.mass_sum hf a L
  have hnn : 0 ≤ (fun l => ∑' k, f (l,k)) := fun _ => tsum_nonneg fun _ => hp _ _
  have hs : Summable f := (summable_prod_of_nonneg (fun _ => hp _ _ : 0 ≤ f)).mpr
    ⟨fun l => (hw (Fibre.qa M a l)).summable,summable_of_sum_le hnn hsum⟩
  exact ⟨hs,hs.tsum_prod.trans_le (Real.tsum_le_of_sum_le hnn hsum)⟩

#print axioms FibreBound.translated_pair
#print axioms Data.faceDensity_eq
#print axioms Data.mass_sum
#print axioms Data.joint_mass_of_hasSum
end Cyclic.Sharp.Lifted
end
