import SharpCoordDualDefs

/-! Character identities, orthogonality on the label fibre, joint measurability. -/
noncomputable section
namespace Cyclic.Sharp.Ext
open MeasureTheory Coord UnitAddTorus Finset
open scoped Classical Matrix ComplexConjugate
set_option autoImplicit false
variable {m d : ℕ} {M : Matrix (Fin m) (Fin d) ℤ}

lemma char_add (ξ : Dual M) (x y : Ext M) : char ξ (x+y) = char ξ x * char ξ y := by
  obtain ⟨⟨a,l⟩,rfl⟩ := lift_surjective M x
  obtain ⟨⟨b,n⟩,rfl⟩ := lift_surjective M y
  obtain ⟨⟨θ,k⟩,rfl⟩ := lift_surjective Mᵀ ξ
  rw [← map_add,Prod.mk_add_mk,char_lift,char_lift,char_lift,pair_add,Twist.phase_add]

lemma char_add_left (ξ η : Dual M) (x : Ext M) :
    char (ξ+η) x = char ξ x * char η x := by
  obtain ⟨⟨a,l⟩,rfl⟩ := lift_surjective M x
  obtain ⟨⟨θ,k⟩,rfl⟩ := lift_surjective Mᵀ ξ
  obtain ⟨⟨φ,j⟩,rfl⟩ := lift_surjective Mᵀ η
  rw [← map_add,Prod.mk_add_mk,char_lift,char_lift,char_lift,pair_add_left,Twist.phase_add]

@[simp] lemma char_zero (ξ : Dual M) : char ξ (0 : Ext M) = 1 := by
  simp [char,pair,Twist.dot]

@[simp] lemma char_zero_left (x : Ext M) : char 0 x = 1 := by
  simp [char,pair,Twist.dot]

@[simp] lemma conj_mul_char (ξ : Dual M) (x : Ext M) : conj (char ξ x) * char ξ x = 1 :=
  Twist.unit_cancel (norm_char ξ x)

@[simp] lemma char_mul_conj (ξ : Dual M) (x : Ext M) : char ξ x * conj (char ξ x) = 1 := by
  rw [mul_comm,conj_mul_char]

lemma char_neg (ξ : Dual M) (x : Ext M) : char ξ (-x) = conj (char ξ x) := by
  apply mul_right_cancel₀ (show char ξ x ≠ 0 by intro e; simpa [e] using norm_char ξ x)
  rw [conj_mul_char,← char_add,neg_add_cancel,char_zero]

lemma char_neg_left (ξ : Dual M) (x : Ext M) : char (-ξ) x = conj (char ξ x) := by
  apply mul_right_cancel₀ (show char ξ x ≠ 0 by intro e; simpa [e] using norm_char ξ x)
  rw [conj_mul_char,← char_add_left,neg_add_cancel,char_zero_left]

lemma char_sub (ξ : Dual M) (x y : Ext M) : char ξ (x-y) = char ξ x * conj (char ξ y) := by
  rw [sub_eq_add_neg,char_add,char_neg]

lemma char_sub_left (ξ η : Dual M) (x : Ext M) :
    char (ξ-η) x = char ξ x * conj (char η x) := by
  rw [sub_eq_add_neg,char_add_left,char_neg_left]

lemma char_base_zero (M : Matrix (Fin m) (Fin d) ℤ) (θ : Torus m) (k : Z d) (l : Z m) :
    char (mk Mᵀ θ k) (mk M 0 l) = mFourier l θ := by
  have h := Twist.mFourier_dot l (rep θ)
  rw [torus_rep] at h
  simp only [char,mk_base,mk_label,pair,rep_zero,Matrix.mulVec_zero,zero_dotProduct,sub_zero]
  rw [h,show Twist.dot k 0 = 0 by simp [Twist.dot],zero_add]

lemma char_dual_zero (M : Matrix (Fin m) (Fin d) ℤ) (a : Torus d) (k : Z d) (l : Z m) :
    char (mk Mᵀ 0 k) (mk M a l) = mFourier k a := by
  have h := Twist.mFourier_dot k (rep a)
  rw [torus_rep] at h
  simp only [char,mk_base,mk_label,pair,rep_zero,dotProduct_zero,sub_zero]
  rw [h,show Twist.dot l 0 = 0 by simp [Twist.dot],add_zero]

theorem integral_char_base {x : Ext M} (hx : x.base = 0) :
    (∫ θ, char (mk Mᵀ θ 0) x ∂haar m) = if x = 0 then (1:ℂ) else 0 := by
  have he : x = mk M 0 x.label := by apply ext <;> simp [hx]
  have h (θ : Torus m) : char (mk Mᵀ θ 0) x = mFourier x.label θ := by
    conv => lhs; rw [he,char_base_zero]
  have hz : x.label = 0 ↔ x = 0 := ⟨fun e => ext hx e,fun e => by rw [e,zero_label]⟩
  simp only [h,torus_integral_char,hz]

lemma measurable_dot {X : Type*} [MeasurableSpace X] {k : X → Z d} {a : X → Vec d}
    (hk : Measurable k) (ha : Measurable a) : Measurable (fun x => Twist.dot (k x) (a x)) := by
  exact Finset.measurable_sum _ fun i _ =>
    ((measurable_of_countable (fun z : Z d => (z i:ℝ))).comp hk).mul
      ((measurable_pi_apply i).comp ha)

lemma measurable_char (M : Matrix (Fin m) (Fin d) ℤ) :
    Measurable (fun z : Dual M × Ext M => char z.1 z.2) := by
  let a := fun z : Dual M × Ext M => rep z.2.base
  let θ := fun z : Dual M × Ext M => rep z.1.base
  have ha : Measurable a := (measurable_rep d).comp ((measurable_base M).comp measurable_snd)
  have ht : Measurable θ := (measurable_rep m).comp ((measurable_base Mᵀ).comp measurable_fst)
  have hm := ((M.map fun z => (z:ℝ)).mulVecLin.continuous_of_finiteDimensional.measurable.comp ha)
  have hb : Measurable (fun z => ((M.map fun z => (z:ℝ)) *ᵥ a z) ⬝ᵥ θ z) :=
    Finset.measurable_sum _ (fun i _ => ((measurable_pi_apply i).comp hm).mul
      ((measurable_pi_apply i).comp ht))
  have h : Continuous Gowers.e := by unfold Gowers.e; fun_prop
  exact h.measurable.comp (((measurable_dot ((measurable_label Mᵀ).comp measurable_fst) ha).add
    (measurable_dot ((measurable_label M).comp measurable_snd) ht)).sub hb)

lemma measurable_char_apply (ξ : Dual M) : Measurable (fun x : Ext M => char ξ x) :=
  (measurable_char M).comp (f := fun x : Ext M => (ξ, x)) (measurable_const.prodMk measurable_id)

lemma measurable_char_left (x : Ext M) : Measurable (fun ξ : Dual M => char ξ x) :=
  (measurable_char M).comp (f := fun ξ : Dual M => (ξ,x)) (measurable_id.prodMk measurable_const)

lemma measurable_hat {f : Ext M → ℂ} (hf : Measurable f) : Measurable (hat f) :=
  ((hf.comp measurable_snd).mul (Complex.continuous_conj.measurable.comp
    (measurable_char M))).stronglyMeasurable.integral_prod_right'.measurable

lemma hat_integrable {f : Ext M → ℂ} (hi : Integrable f (μ M)) (ξ : Dual M) :
    Integrable (fun x => f x * conj (char ξ x)) (μ M) := by
  apply hi.mul_bdd (c := 1)
    (Complex.continuous_conj.measurable.comp (measurable_char_apply ξ)).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by simp

lemma norm_hat_le (f : Ext M → ℂ) (ξ : Dual M) :
    ‖hat f ξ‖ ≤ ∫ x, ‖f x‖ ∂μ M := by
  apply (norm_integral_le_integral_norm _).trans
  simp only [norm_mul,Complex.norm_conj,norm_char,mul_one,le_refl]

#print axioms char_add
#print axioms char_add_left
#print axioms integral_char_base
#print axioms measurable_char
#print axioms measurable_hat
end Cyclic.Sharp.Ext
