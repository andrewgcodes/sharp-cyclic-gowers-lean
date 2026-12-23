import ShortLiftWeighted

/-! Exact radius zero. The affine correction has few values, and its
joint defect factors through the defect of the corrected function. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Short.Lift
open Cube Counting Individual
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
variable {n p d e : ℕ}

omit [Module ℚ V] in
theorem exact_covered (f : H → V) {K : ℝ} (hk : 1 ≤ K) (hf : len (defects f) ≤ K) :
    covered (exactBalls V) (fun _ => True) f K := by
  refine ⟨?_,(defects f).card,hf,?_⟩
  · rw [num_univ]
    exact div_le_self (size_nonneg H) hk
  intro h
  let E := (defects f).equivFin
  refine ⟨fun i => f h - (E.symm i).val,?_⟩
  intro a b _ _ hab
  let t : defects f := ⟨_,defect_mem f h b⟩
  refine ⟨E t,?_⟩
  change f a - f b - (f h - (E.symm (E t)).val) = 0
  rw [Equiv.symm_apply_apply]
  change f a - f b - (f h - defect f h b) = 0
  rw [defect,← hab,sub_add_cancel]
  abel

theorem exact_stable : Stable (exactBalls V) := by
  intro q t x hx
  change x = 0 at hx
  change q • x = 0
  rw [hx,smul_zero]

theorem Correction.tags {f g : H → V} (h : Correction n f g)
    (hf : len (defects f) ≤ (2:ℝ)^n) :
    len (values (f-g)) ≤ ((2:ℝ)^n)^360387 := by
  obtain ⟨_,X,T,hX,_,he⟩ := h
  have hs : values (f-g) ⊆ (X.image (fun t => f t - T t)) + (defects f - defects f) := by
    apply image_subset_iff.mpr
    intro x _
    obtain ⟨t,ht,u,v,heq,hg⟩ := he x
    refine mem_add.mpr ⟨_,mem_image_of_mem (fun t => f t - T t) ht,_,
      sub_mem_sub (defect_mem f x v) (defect_mem f t u),?_⟩
    rw [Pi.sub_apply,hg,defect,defect,heq]
    abel
  refine (len_mono hs).trans ((len_add _ _).trans ?_)
  rw [show 360387 = 360385+2 by rfl,pow_add,sq]
  exact mul_le_mul ((len_image _ _).trans hX)
    ((len_sub _ _).trans (mul_le_mul hf hf (len_nonneg _) (by positivity)))
    (len_nonneg _) (by positivity)

theorem Correction.defect_bound {f g : H → V} (h : Correction n f g)
    (hf : len (defects f) ≤ (2:ℝ)^n) : len (defects g) ≤ (2:ℝ)^(2000000*n) := by
  have ht := (defect_size_of_values (f-g)).trans
    (pow_le_pow_left₀ (len_nonneg _) (h.tags hf) 3)
  have hh := (def_len_sub f (f-g)).trans (mul_le_mul hf ht (len_nonneg _) (by positivity))
  rw [sub_sub_cancel,← pow_mul,mul_comm ((2:ℝ)^n),← pow_succ,← pow_mul] at hh
  exact hh.trans (pow_le_pow_right₀ (by norm_num) (by omega))

omit [Fintype H] in
theorem additive_zero {N : ℕ} (hn : 0 < N) (hann : ∀ a : H, N • a = 0)
    (u : H → V) (hu : ∀ a b, defect u a b = 0) (a : H) : u a = 0 := by
  let U : H →+ V := AddMonoidHom.mk' u (fun x y => (sub_eq_zero.mp (hu x y)).symm)
  have h : N • U a = 0 := by rw [← map_nsmul,hann,map_zero]
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_eq_zero] at h
  exact h.resolve_left (Nat.cast_ne_zero.mpr hn.ne')

omit [Fintype H] in
theorem exact_primitive {N : ℕ} (hn : 0 < N) (hann : ∀ a : H, N • a = 0)
    (g : H → V) (P : Fin d → V) (w : H → H → Fin d → ℤ) (ψ : H → Fin d → ℚ)
    (he : ∀ x y, defect g x y = ∑ i, w x y i • P i)
    (hψ : ∀ x y i, defect ψ x y i = (w x y i : ℚ)) (a : H) :
    g a = Fintype.linearCombination ℚ P (ψ a) := by
  let A := Fintype.linearCombination ℚ P
  apply sub_eq_zero.mp
  apply additive_zero hn hann (fun a => g a - A (ψ a)) _ a
  intro x y
  have h₁ : A (defect ψ x y) = defect g x y := by
    rw [he, show defect ψ x y = rat (w x y) from funext (hψ x y)]
    exact Individual.evaluate_int _ _
  simp only [defect,map_sub,map_add] at h₁ ⊢
  rw [sub_add_sub_comm,sub_sub_sub_comm,h₁,sub_self]

omit [Fintype H] in
theorem normalize_defect (ψ : H → Fin d → ℚ) (a b : H) :
    defect (fun u => ψ u - ψ 0) a b = defect ψ a b - ψ 0 := by
  funext i
  simp only [defect,Pi.sub_apply,Pi.add_apply]
  ring

set_option exponentiation.threshold 5000000 in
theorem normalize_bound (hn : 2 ≤ n) {x y : ℚ}
    (hx : |x| ≤ (2:ℚ)^(n^4200000)) (hy : |y| ≤ (2:ℚ)^(n^4200000)) :
    |x-y| ≤ (2:ℚ)^(n^5000000) := by
  refine (abs_sub _ _).trans ((add_le_add hx hy).trans ?_)
  rw [← mul_two, ← pow_succ]
  apply pow_le_pow_right₀ (by norm_num)
  have hn' : 0 < n := Nat.zero_lt_of_lt hn
  have h : 1 ≤ n^4200000 := Nat.one_le_pow _ n hn'
  refine (Nat.add_le_add_left h _).trans ?_
  rw [← mul_two]
  exact (Nat.mul_le_mul_left _ hn).trans ((pow_succ n 4200000).symm.le.trans
    (Nat.pow_le_pow_right hn' (by decide)))

/-- The normalized lift has a rational-linear readout. -/
theorem linear_lifts (hn : 2 ≤ n) (hp : Nat.Prime p) (hlarge : 2^(n^50) < p)
    (hann : ∀ x : H, p^e • x = 0) (f : H → V) (hf : len (defects f) ≤ (2:ℝ)^n) :
    ∃ d ≤ n^700000, ∃ (z : H → Fin d → ℚ) (A : (Fin d → ℚ) →ₗ[ℚ] V) (t : H → V),
      z 0 = 0 ∧ (∀ x i, |z x i| ≤ (2:ℚ)^(n^5000000)) ∧
      (∀ x y i, ∃ a : ℤ, defect z x y i = (a : ℚ)) ∧
      (∀ x i, ∃ a : ℤ, (p^e : ℕ) • z x i = (a : ℚ)) ∧
      len (values t) ≤ (2:ℝ)^(2000000*n) ∧ len (defects z) ≤ (2:ℝ)^(2000000*n) ∧
      ∀ x, f x = A (z x) + t x := by
  have hF := exact_covered f ((by norm_num : (1:ℝ) ≤ 2).trans (power_two hn)) hf
  obtain ⟨g,hg,d,hd,P,w,ψ,_,_,he,_,hψ,hb,_,hfac⟩ :=
    weighted_lifts_of hn hp hlarge hann _ exact_stable f hF 1 (le_refl 4200000)
  let A := Fintype.linearCombination ℚ P
  have he' (x y : H) : defect g x y = ∑ i, w x y i • P i := by
    have h := he x y
    change (1 : ℤ) • defect g x y - _ = 0 at h
    rwa [one_smul,sub_eq_zero] at h
  have eg (x) : g x = A (ψ x) := exact_primitive (pow_pos hp.pos _) hann g P w ψ he' hψ x
  let z := fun a => ψ a - ψ 0
  let t := fun a => (f-g) a + A (ψ 0)
  have hz (x y : H) : defect z x y = rat (w x y) - ψ 0 := by
    rw [show defect z x y = _ from normalize_defect ψ x y, show defect ψ x y = _ from funext (hψ x y)]
    rfl
  have hi (x y : H) (i : Fin d) : ∃ a : ℤ, defect z x y i = (a : ℚ) := by
    have h₀ := hψ 0 0 i
    simp [defect] at h₀
    refine ⟨w x y i - w 0 0 i,?_⟩
    rw [hz, Pi.sub_apply,h₀,Int.cast_sub]
    rfl
  refine ⟨d,hd,z,A,t,sub_self _,fun x i => normalize_bound hn (hb x i) (hb 0 i),hi,
    lift_integral hann z hi,?_,?_,?_⟩
  · have hsub : values t ⊆ (values (f-g)).image (fun v => v + A (ψ 0)) := by
      apply image_subset_iff.mpr
      exact fun x _ => mem_image_of_mem _ (value_mem (f-g) x)
    refine (len_mono hsub).trans ((len_image _ _).trans ((hg.tags hf).trans ?_))
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · refine (defect_size_mono g z ?_).trans (hg.defect_bound hf)
    intro x y a b h
    rw [hz,hz,hfac x y a b h]
  · intro x
    simp only [z,t,Pi.sub_apply,map_sub,eg]
    abel

#print axioms Correction.tags
#print axioms exact_primitive
#print axioms linear_lifts

end Cyclic.Short.Lift
end
