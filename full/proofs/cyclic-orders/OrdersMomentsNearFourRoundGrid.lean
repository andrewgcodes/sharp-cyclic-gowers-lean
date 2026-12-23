import OrdersMomentsNearFourRoundBase

/-! Scale the reduced coordinates to grid spacing at most one. The
residual is taken in an orthonormal basis of the whole ambient space;
on a period it vanishes identically. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric
open Module Finset
open scoped Classical BigOperators
set_option autoImplicit false

namespace SnapGrid

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [AddCommGroup G] {r h : ℕ}

def width (h : ℕ) := (2:ℝ)^(4*h+1)

lemma width_le (hr : r ≤ h) : ((r:ℝ)+2) * (2:ℝ)^(3*r) ≤ width h := by
  have ht : r+2 ≤ 2^(r+1) := Nat.lt_two_pow_self (n := r+1)
  have ht' : (r:ℝ)+2 ≤ 2^(r+1) := by exact_mod_cast ht
  refine (mul_le_mul_of_nonneg_right ht' (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

omit [FiniteDimensional ℝ E] in
lemma residual_bound (hr : r ≤ h) (β : Fin r → E) (c : E →ₗ[ℝ] Vec r)
    (hc : ∀ i x, |c x i| * ‖β i‖ ≤ (2:ℝ)^(3*r) * ‖x‖) (x : E) :
    ‖x - ∑ i, c x i • β i‖ ≤ width h * ‖x‖ := by
  have ht := (norm_sum_le univ (fun i => c x i • β i)).trans
    (sum_le_sum (s := univ) (g := fun _ => (2:ℝ)^(3*r) * ‖x‖) (fun i _ => by
      rw [norm_smul,Real.norm_eq_abs]
      exact hc i x))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  refine (norm_sub_le _ _).trans ((add_le_add le_rfl ht).trans ?_)
  have hp : 1 ≤ (2:ℝ)^(3*r) := one_le_pow₀ (by norm_num)
  have he := mul_le_mul_of_nonneg_right (width_le hr) (norm_nonneg x)
  nlinarith only [he,mul_le_mul_of_nonneg_right hp (norm_nonneg x),norm_nonneg x]

lemma scaled_bound (hr : r ≤ h) {b t X : ℝ} (hb : 1 ≤ b)
    (hc : |t| * b ≤ (2:ℝ)^(3*r) * X) (hx : 0 ≤ X) :
    |(⌈b⌉₊:ℝ) * t| ≤ width h * X := by
  have he : (⌈b⌉₊:ℝ) ≤ 2*b := by
    have := Nat.ceil_lt_add_one (zero_le_one.trans hb)
    linarith
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  calc
    _ ≤ (2*b)*|t| := mul_le_mul_of_nonneg_right he (abs_nonneg _)
    _ = 2 * (|t| * b) := by ring
    _ ≤ 2 * ((2:ℝ)^(3*r) * X) := mul_le_mul_of_nonneg_left hc (by norm_num)
    _ ≤ ((r:ℝ)+2) * ((2:ℝ)^(3*r) * X) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by positivity)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (width_le hr) hx

theorem build (π : E →+ G) (hπ : Far π 1) :
    ∃ r ≤ finrank ℝ E, Nonempty (Grid π (Fin r ⊕ Fin (finrank ℝ E)) (width (finrank ℝ E))) := by
  let r := finrank ℝ (Submodule.span ℝ (lattice π : Set E))
  have hr : r ≤ finrank ℝ E := Submodule.finrank_le _
  obtain ⟨β,c,hβ,hc,hx,hp,hb,_⟩ := reduced (lattice π) (locally_finite hπ) (r := r) rfl
  let u := stdOrthonormalBasis ℝ E
  let F : E →+ E :=
    ⟨⟨fun x => x - ∑ i, c x i • β i,by simp⟩,by
      intro x y
      simp only [map_add,Pi.add_apply,add_smul,sum_add_distrib]
      abel⟩
  let n := fun i => ⌈‖β i‖⌉₊
  have hn (i) : 0 < (n i : ℝ) := lt_of_lt_of_le (hp i) (Nat.le_ceil _)
  have h₁ (i) : 1 ≤ ‖β i‖ := by
    by_contra! h
    exact (norm_pos_iff.mp (hp i)) (hπ _ (hβ i) h.le)
  let B : Fin r → E := fun i => (n i:ℝ)⁻¹ • β i
  let d : Fin r → E →+ ℝ := fun i =>
    ⟨⟨fun x => (n i:ℝ) * c x i, by simp⟩,by intros; simp [mul_add]⟩
  let t := fun j => ((innerSL ℝ (u j)).toLinearMap.toAddMonoidHom.comp F)
  have hu (j x) : t j x = inner ℝ (u j) (F x) := rfl
  have hF (x) : F x = x - ∑ i, c x i • β i := rfl
  have hd (i x) : d i x = (n i:ℝ) * c x i := rfl
  refine ⟨r,hr,⟨⟨Sum.elim B u,Sum.elim d t,?_,?_,?_,?_⟩⟩⟩
  · rintro (i|j)
    · change ‖(n i:ℝ)⁻¹ • β i‖ ≤ 1
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hn i)),
        inv_mul_le_iff₀ (hn i),mul_one]
      exact Nat.le_ceil _
    · exact (u.norm_eq_one _).le
  · rintro (i|j) x
    · exact scaled_bound hr (h₁ i) (hb i x) (norm_nonneg _)
    · change |t j x| ≤ _
      rw [hu,← Real.norm_eq_abs]
      refine (norm_inner_le_norm _ _).trans ?_
      rw [u.norm_eq_one,one_mul,hF]
      exact residual_bound hr β c hb x
  · intro x h
    rintro (i|j)
    · obtain ⟨z,hz⟩ := hc x h i
      exact ⟨n i * z,by rw [Sum.elim_inl,hd,hz,Int.cast_mul,Int.cast_natCast]⟩
    · have hz : F x = 0 := by rw [hF]; exact sub_eq_zero.mpr (hx _ (Submodule.subset_span h))
      exact ⟨0,by simp only [Sum.elim_inr,hu,hz,inner_zero_right,Int.cast_zero]⟩
  · intro x
    have hs (i) : d i x • B i = c x i • β i := by
      rw [hd]
      change ((n i:ℝ)*c x i) • ((n i:ℝ)⁻¹ • β i) = _
      rw [← mul_smul,mul_comm (n i:ℝ),mul_assoc,mul_inv_cancel₀ (hn i).ne',mul_one]
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,hs,hu,u.sum_repr',hF,add_sub_cancel]

#print axioms build
end SnapGrid
end Cyclic.Orders.NearFour.Metric
end
