import CoordMetric
import Mathlib.Analysis.InnerProductSpace.Basic

/-! Right-lattice-invariant readouts and complex-valued Lipschitz extension. -/
noncomputable section
namespace Cyclic.Coord
open scoped NNReal RealInnerProductSpace
set_option autoImplicit false

/-- Metric projection onto the closed complex unit disc. -/
def clip (z : ℂ) : ℂ := if ‖z‖ ≤ 1 then z else ‖z‖⁻¹ • z

lemma clip_eq {z : ℂ} (h : ‖z‖ ≤ 1) : clip z = z := if_pos h

lemma clip_out {z : ℂ} (h : 1 < ‖z‖) : ‖clip z‖ = 1 ∧ z = ‖z‖ • clip z := by
  have hp : 0 < ‖z‖ := zero_lt_one.trans h
  rw [clip,if_neg h.not_ge,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
    inv_mul_cancel₀ hp.ne',smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
  exact ⟨rfl,rfl⟩

lemma norm_clip (z : ℂ) : ‖clip z‖ ≤ 1 := by
  rcases le_or_gt ‖z‖ 1 with h|h
  · rwa [clip_eq h]
  exact (clip_out h).1.le

lemma clip_variation (z w : ℂ) (hw : ‖w‖ ≤ 1) : ⟪z - clip z, w - clip z⟫ ≤ 0 := by
  rcases le_or_gt ‖z‖ 1 with h|h
  · simp [clip_eq h]
  obtain ⟨hz,he⟩ := clip_out h
  have h' : ⟪clip z,w⟫ ≤ 1 := by simpa [hz] using
    (real_inner_le_norm (clip z) w).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
  have e : z - clip z = (‖z‖ - 1) • clip z := by rw [sub_smul,one_smul,← he]
  rw [e,real_inner_smul_left,inner_sub_right,real_inner_self_eq_norm_sq,hz,one_pow]
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.le) (sub_nonpos.mpr h')

theorem clip_contract (z w : ℂ) : ‖clip z - clip w‖ ≤ ‖z - w‖ := by
  have h1 := clip_variation z _ (norm_clip w)
  have h2 := clip_variation w _ (norm_clip z)
  have h : ‖clip z - clip w‖ ^ 2 ≤ ⟪z-w,clip z-clip w⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left,inner_sub_right] at h1 h2 ⊢
    linarith
  have h' := h.trans (real_inner_le_norm _ _)
  rcases (norm_nonneg (clip z - clip w)).eq_or_lt with he|he
  · rw [← he]; exact norm_nonneg _
  rw [sq] at h'
  exact le_of_mul_le_mul_right h' he

namespace Model
variable {d : ℕ} {G : Model d} {A L : ℝ} {F : Vec d → ℂ}

lemma Invariant.eq (h : G.Invariant F) {x y : Vec d} (he : G.EquivMod x y) :
    F x = F y := by
  obtain ⟨a,ha,rfl⟩ := equiv_iff.mp he
  exact (h x a ha).symm

lemma Decoder.eq (h : G.Decoder A L F) {x y : Vec d} (he : G.EquivMod x y) :
    F x = F y := by
  have h' := h.2 x y
  simp [G.dist_zero he] at h'
  exact sub_eq_zero.mp h'

lemma Decoder.invariant (h : G.Decoder A L F) : G.Invariant F :=
  fun x _ ha => (h.eq (G.equiv_mul ha x)).symm

lemma Decoder.step (h : G.Decoder A L F) (hL : 0 ≤ L) (b x : Vec d) :
    ‖F (G.mul b x) - F x‖ ≤ L * ‖b‖ := by
  rw [norm_sub_rev]
  exact (h.2 _ _).trans (mul_le_mul_of_nonneg_left (G.dist_step b x) hL)

lemma Decoder.word (h : G.Decoder A L F) (hL : 0 ≤ L) (x y : Vec d) :
    ‖F x - F y‖ ≤ L * G.wordDist x y :=
  (h.2 x y).trans (mul_le_mul_of_nonneg_left (G.compare_word x y).1 hL)

lemma Decoder.quotient (h : G.Decoder A L F) (hL : 0 ≤ L) :
    ∃ f : G.Space → ℂ, (∀ x, f (G.project x) = F x) ∧
      (∀ p, ‖f p‖ ≤ A) ∧ LipschitzWith ⟨L,hL⟩ f := by
  let f : G.Space → ℂ := Quotient.lift (fun x : G.Point => F x)
    (fun _ _ he => h.eq (QuotientGroup.leftRel_apply.mp he))
  refine ⟨f,fun _ => rfl,?_,lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  · intro p
    obtain ⟨x,rfl⟩ := G.project_surjective p
    exact h.1 x
  · intro p q
    obtain ⟨x,rfl⟩ := G.project_surjective p
    obtain ⟨y,rfl⟩ := G.project_surjective q
    rw [dist_eq_norm_sub]
    exact h.2 x y

lemma Decoder.scale (h : G.Decoder A L F) (z : ℂ) :
    G.Decoder (‖z‖*A) (‖z‖*L) (fun x => z * F x) := by
  refine ⟨fun x => ?_,fun x y => ?_⟩
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h.1 x) (norm_nonneg _)
  · rw [← mul_sub,norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.2 x y) (norm_nonneg _)

theorem decoder_of_steps (G : Model d) (hL : 0 ≤ L)
    (ha : ∀ x, ‖F x‖ ≤ A) (hi : G.Invariant F)
    (hs : ∀ b x, ‖F (G.mul b x) - F x‖ ≤ L * ‖b‖) : G.Decoder A L F := by
  refine ⟨ha,fun x y => le_mul_inf (G.costs_nonempty x y) hL ?_⟩
  rintro r ⟨z,hz,he⟩
  rw [← hi.eq he]
  exact hz.telescoping (fun b _ => hs b)

theorem decoder_of_generators (G : Model d) (hL : 0 ≤ L)
    (ha : ∀ x, ‖F x‖ ≤ A) (hi : G.Invariant F)
    (hs : ∀ i t x, ‖F (G.mul (axis i t) x) - F x‖ ≤ L * |t|) :
    G.Decoder A (d * L) F := by
  refine G.decoder_of_steps (mul_nonneg (Nat.cast_nonneg _) hL) ha hi ?_
  intro b x
  obtain ⟨r,hc,hr⟩ := G.ordered_word b x
  rw [norm_sub_rev,mul_comm (d : ℝ),mul_assoc]
  exact (hc.telescoping (by
    rintro _ ⟨i,t,rfl⟩ u
    rw [norm_axis]
    exact hs _ _ _)).trans (mul_le_mul_of_nonneg_left hr hL)

/-- Small increments suffice whenever the global bound pays for larger increments. -/
theorem decoder_of_small_steps (G : Model d) {r : ℝ} (hL : 0 ≤ L) (hr : A+A ≤ L*r)
    (ha : ∀ x, ‖F x‖ ≤ A) (hi : G.Invariant F)
    (hs : ∀ b x, ‖b‖ < r → ‖F (G.mul b x) - F x‖ ≤ L * ‖b‖) : G.Decoder A L F := by
  refine G.decoder_of_steps hL ha hi ?_
  intro b x
  rcases lt_or_ge ‖b‖ r with h|h
  · exact hs b x h
  exact (norm_sub_le _ _).trans ((add_le_add (ha _) (ha _)).trans
    (hr.trans (mul_le_mul_of_nonneg_left h hL)))

private theorem extend_real {ι : Type} (G : Model d) (p : ι → Vec d) (f : ι → ℝ)
    (hL : 0 ≤ L) (hf : ∀ i j, |f i - f j| ≤ L * G.dist (p i) (p j)) :
    ∃ g : Vec d → ℝ, (∀ i, g (p i) = f i) ∧ ∀ x y, |g x - g y| ≤ L * G.dist x y := by
  let q := fun i => G.project (p i)
  have he : Function.FactorsThrough f q := by
    intro i j h
    have hh := hf i j
    simp [G.dist_zero (G.project_eq.mp h)] at hh
    exact sub_eq_zero.mp hh
  let u := Function.extend q f (fun _ => 0)
  have hup (i : ι) : u (q i) = f i := he.extend_apply _ i
  have hu : LipschitzOnWith ⟨L,hL⟩ u (Set.range q) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    rw [hup,hup,Real.dist_eq]
    exact hf i j
  obtain ⟨g,hg,heq⟩ := hu.extend_real
  refine ⟨fun x => g (G.project x),fun i => ?_,fun x y => ?_⟩
  · exact (heq (Set.mem_range_self i)).symm.trans (hup i)
  · rw [← Real.dist_eq]
    exact hg.dist_le_mul _ _

/-- McShane extension of the two real components, followed by
nonexpanding disc projection. No injectivity or choice of section is needed. -/
theorem extend_decoder {ι : Type} (G : Model d) (p : ι → Vec d) (f : ι → ℂ)
    (hL : 0 ≤ L) (ha : ∀ i, ‖f i‖ ≤ 1)
    (hf : ∀ i j, ‖f i - f j‖ ≤ L * G.dist (p i) (p j)) :
    ∃ F, G.Decoder 1 (Real.sqrt 2 * L) F ∧ ∀ i, F (p i) = f i := by
  obtain ⟨u,hu,hul⟩ := G.extend_real p (fun i => (f i).re) hL
    (fun i j => (Complex.abs_re_le_norm (f i - f j)).trans (hf i j))
  obtain ⟨v,hv,hvl⟩ := G.extend_real p (fun i => (f i).im) hL
    (fun i j => (Complex.abs_im_le_norm (f i - f j)).trans (hf i j))
  let g : Vec d → ℂ := fun x => ⟨u x,v x⟩
  refine ⟨fun x => clip (g x),⟨fun _ => norm_clip _,fun x y => ?_⟩,fun i => ?_⟩
  · apply (clip_contract _ _).trans
    have hD := G.dist_nonneg x y
    have hq := mul_nonneg hL hD
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [Complex.sq_norm,Complex.normSq_apply,mul_assoc,mul_pow,Real.sq_sqrt (by norm_num)]
    have hr := sq_le_sq.mpr ((hul x y).trans (le_abs_self _))
    have hi := sq_le_sq.mpr ((hvl x y).trans (le_abs_self _))
    change (u x - u y) * (u x - u y) + (v x - v y) * (v x - v y) ≤ _
    linarith
  · have he : g (p i) = f i := Complex.ext (hu i) (hv i)
    simp only [he,clip_eq (ha i)]

/-- Normalization for the full (supremum plus seminorm) bound. -/
theorem Decoder.normalize (h : G.Decoder 1 L F) (hL : 0 ≤ L) :
    ∃ A' L' : ℝ, 0 ≤ A' ∧ 0 ≤ L' ∧ A'+L'=1 ∧
      G.Decoder A' L' (fun x => (((1 + L)⁻¹ : ℝ) : ℂ) * F x) := by
  let z : ℂ := ((1 + L)⁻¹ : ℝ)
  refine ⟨‖z‖ * 1,‖z‖ * L,by positivity,by positivity,?_,h.scale z⟩
  rw [← mul_add]
  have hp : 0 < 1 + L := by positivity
  simp only [z,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']

#print axioms clip_contract
#print axioms Decoder.quotient
#print axioms decoder_of_steps
#print axioms decoder_of_generators
#print axioms extend_decoder
#print axioms Decoder.normalize
end Model
end Cyclic.Coord
