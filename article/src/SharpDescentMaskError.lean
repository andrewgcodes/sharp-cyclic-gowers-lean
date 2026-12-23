import SharpDescentMaskStars
import SharpLinkApprox

/-! Stability of finite Fourier sums in the sixteen L² inputs. Replacing
one vertex costs at most its L² error, independent of the chosen finite
set of frequencies. -/
noncomputable section
namespace Cyclic.Sharp.Vertical
open MeasureTheory UnitAddTorus Finset
open scoped Classical
set_option autoImplicit false

variable {k d : ℕ} {f g : Vtx → Torus d → ℂ}

def UnitFamily (f : Vtx → Torus d → ℂ) : Prop :=
  (∀ w, Measurable (f w)) ∧ ∀ w x, ‖f w x‖ ≤ 1

lemma UnitFamily.square (hf : UnitFamily f) (w : Vtx) : MemLp (f w) 2 (haar d) :=
  Assembly.mem_square (hf.1 w) (hf.2 w)

lemma UnitFamily.mass_le (hf : UnitFamily f) (w : Vtx) (T : Finset (Z d)) :
    mass (mFourierCoeff (f w)) T ≤ 1 := by
  apply (torus_bessel (hf.square w) T).trans
  have hi : MemLp (f w) ((2:ℕ):ENNReal) (haar d) := by simpa using hf.square w
  apply (integral_mono (hi.integrable_norm_pow (by decide)) (integrable_const (1:ℝ))
    (fun x => pow_le_one₀ (norm_nonneg _) (hf.2 w x))).trans
  simp

lemma total_bound (hk : 2 ≤ k) (hf : UnitFamily f) (U : Finset (Labels k d)) :
    ∑ q ∈ U, ‖modes f q.val‖ ≤ 1 := by
  simpa only [one_pow,prod_const_one] using
    modes_bound hk U f (fun _ => 1) (fun _ => zero_le_one)
      (fun w T => by rw [one_pow]; exact hf.mass_le w T)

def mix (S : Finset Vtx) (f g : Vtx → Torus d → ℂ) (w : Vtx) :=
  if w ∈ S then f w else g w

lemma UnitFamily.mix (hf : UnitFamily f) (hg : UnitFamily g) (S : Finset Vtx) :
    UnitFamily (mix S f g) := by
  constructor
  · intro w
    unfold Vertical.mix
    split
    · exact hf.1 _
    · exact hg.1 _
  · intro w
    unfold Vertical.mix
    split
    · exact hf.2 _
    · exact hg.2 _

def changeOne (f g : Vtx → Torus d → ℂ) (w i : Vtx) :=
  if i=w then f w - g w else f i

lemma modes_difference (hf : UnitFamily f) (hg : UnitFamily g) (w : Vtx)
    (h : ∀ i, i ≠ w → f i = g i) (q : Vtx → Z d) :
    modes f q - modes g q = modes (changeOne f g w) q := by
  unfold modes weight
  rw [← mul_prod_erase _ _ (mem_univ w),← mul_prod_erase univ
    (fun i => Gowers.twist i.card (mFourierCoeff (g i) (q i))) (mem_univ w),
    ← mul_prod_erase univ (fun i => Gowers.twist i.card
      (mFourierCoeff (changeOne f g w i) (q i))) (mem_univ w)]
  have he : (∏ i ∈ univ.erase w, Gowers.twist i.card (mFourierCoeff (g i) (q i))) =
      ∏ i ∈ univ.erase w, Gowers.twist i.card (mFourierCoeff (f i) (q i)) := by
    apply prod_congr rfl
    intro i hi
    rw [h i (mem_erase.mp hi).1]
  rw [he,← sub_mul]
  apply congrArg₂ (· * ·)
  · rw [changeOne,if_pos rfl,coeff_sub (hg.square w) (hf.square w)]
    unfold Gowers.twist
    split <;> simp
  apply prod_congr rfl
  intro i hi
  rw [changeOne,if_neg (mem_erase.mp hi).1]

lemma replacement (hk : 2 ≤ k) {ε : ℝ} (hε : 0 ≤ ε)
    (hf : UnitFamily f) (hg : UnitFamily g) (w : Vtx) (h : ∀ i, i ≠ w → f i = g i)
    (hw : (∫ x, ‖f w x - g w x‖^2 ∂haar d) ≤ ε^2) (U : Finset (Labels k d)) :
    ‖(∑ q ∈ U, modes f q.val) - ∑ q ∈ U, modes g q.val‖ ≤ ε := by
  rw [← sum_sub_distrib]
  simp only [modes_difference hf hg w h]
  apply (norm_sum_le _ _).trans
  let b := fun i => if i=w then ε else 1
  have hb (i : Vtx) : 0 ≤ b i := by unfold b; split <;> positivity
  have he (i : Vtx) (T : Finset (Z d)) : mass (mFourierCoeff (changeOne f g w i)) T ≤ (b i)^2 := by
    by_cases hi : i = w
    · subst i
      rw [changeOne,if_pos rfl,show b w = ε from if_pos rfl]
      exact (torus_bessel ((hf.square w).sub (hg.square w)) T).trans hw
    · simp only [changeOne,b,if_neg hi,one_pow]
      exact hf.mass_le i _
  exact (modes_bound hk U _ b hb he).trans_eq (by simp [b])

theorem sums_close (hk : 2 ≤ k) {ε : ℝ} (hε : 0 ≤ ε)
    (hf : UnitFamily f) (hg : UnitFamily g)
    (he : ∀ i, (∫ x, ‖f i x - g i x‖^2 ∂haar d) ≤ ε^2) (U : Finset (Labels k d)) :
    ‖(∑ q ∈ U, modes f q.val) - ∑ q ∈ U, modes g q.val‖ ≤ 16*ε := by
  let R := fun S => ∑ q ∈ U, modes (mix S f g) q.val
  have h (S : Finset Vtx) : ‖R S - R ∅‖ ≤ S.card * ε := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert w S hw ih =>
      rw [card_insert_of_notMem hw,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ ε]
      apply (norm_sub_le_norm_sub_add_norm_sub _ (R S) _).trans
      apply add_le_add _ ih
      apply replacement hk hε (hf.mix hg _) (hf.mix hg _) w
      · intro i hi; simp only [mix,mem_insert,hi,false_or]
      · simpa [mix,hw] using he w
  have hc : (univ : Finset Vtx).card = 16 := by simp [Vtx,Gowers.Slots]
  have h₁ : mix univ f g = f := by ext; simp [mix]
  have h₂ : mix ∅ f g = g := by ext; simp [mix]
  simpa only [R,hc,h₁,h₂,Nat.cast_ofNat] using h univ

#print axioms total_bound
#print axioms sums_close

end Cyclic.Sharp.Vertical
