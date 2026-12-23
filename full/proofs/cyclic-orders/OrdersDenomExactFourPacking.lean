import OrdersDenomExactFourPeriods

/-! Count the whole coordinate box via the small integral representatives
of projected vectors. This avoids a covolume formula for a primitive
orthogonal projection. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Periods
open Finset Module Anchor
open scoped Classical
set_option autoImplicit false
variable {d m n b g r : ℕ} {u : Fin d → Z m}

lemma bound_lift (hd : d ≤ 2^g) :
    2^(g+b+n) + 1 + d*2^(n+2) ≤ 2^(g+b+n+3) := by
  have hv : d*2^(n+2) ≤ 2^(g+b+n+2) := by
    refine (Nat.mul_le_mul_right _ hd).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add (2:ℕ) (g+b+n) 2] at hv
  rw [pow_add (2:ℕ) (g+b+n) 3]
  have : 1 ≤ 2^(g+b+n) := Nat.one_le_two_pow
  omega

lemma count_lattice (hd : d ≤ 2^g) {I : Type} [Fintype I]
    (f : I → E u (2^(n+2))) (hi : Function.Injective f)
    (hm : ∀ i, f i ∈ lattice u (2^(n+2))) (hb : ∀ i, ‖f i‖ ≤ (2:ℝ)^(g+b+n)) :
    Fintype.card I ≤ 2^((g+b+n+5)*d) := by
  choose z hz hw using fun i => lift_small (R := 2^(g+b+n)) (hm i) (by exact_mod_cast hb i)
  have hin : Function.Injective z := by
    intro i j h
    exact hi (by rw [← hz,← hz,h])
  have hs : univ.image z ⊆ box d (2^(g+b+n+3)) := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_box.mpr (fun j => (hw i j).trans (bound_lift hd))
  have h := card_le_card hs
  rw [card_image_of_injective _ hin,card_univ,card_box] at h
  rw [pow_mul]
  refine h.trans (Nat.pow_le_pow_left ?_ d)
  have : 1 ≤ 2^(g+b+n+3) := Nat.one_le_two_pow
  rw [show g+b+n+5=g+b+n+3+2 by omega,pow_add (2:ℕ) (g+b+n+3) 2]
  omega

lemma count_widths (hd : d ≤ 2^g) (hr : r ≤ d)
    {β : Fin r → E u (2^(n+2))} (hβ : ∀ i, β i ∈ lattice u (2^(n+2)))
    {dual : E u (2^(n+2)) →ₗ[ℝ] Vec r}
    (he : ∀ i j, dual (β j) i = if i = j then 1 else 0)
    {W : Fin r → ℕ} (hw : ∀ i, (W i:ℝ)*‖β i‖ ≤ (2:ℝ)^(b+n)) :
    (∏ i, (2+(W i+1))) ≤ 2^((g+b+n+7)*d) := by
  let I := ∀ i, Fin (1+W i)
  let f (x : I) := ∑ i, (x i).val • β i
  have hδ (x : I) (i) : dual (f x) i = (x i).val := by
    simp [f,map_sum,Finset.sum_apply,he]
  have hi : Function.Injective f := by
    intro x y hxy
    ext i
    exact Nat.cast_injective (R := ℝ) (by rw [← hδ,← hδ,hxy])
  have hm (x : I) : f x ∈ lattice u (2^(n+2)) :=
    Submodule.sum_mem _ fun i _ => by rw [← natCast_zsmul]; exact Submodule.smul_mem _ _ (hβ i)
  have hb (x : I) : ‖f x‖ ≤ (2:ℝ)^(g+b+n) := by
    have h₁ (i : Fin r) (_ : i ∈ univ) : ‖(x i).val • β i‖ ≤ (2:ℝ)^(b+n) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by have := (x i).isLt; omega :
        (x i).val ≤ W i)) (norm_nonneg _)).trans (hw i)
    refine ((norm_sum_le _ _).trans (sum_le_sum h₁)).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.add_assoc,pow_add (2:ℝ) g (b+n)]
    exact mul_le_mul_of_nonneg_right (show (r:ℝ) ≤ 2^g by exact_mod_cast hr.trans hd) (by positivity)
  have hp := count_lattice hd f hi hm hb
  simp only [I,Fintype.card_pi,Fintype.card_fin] at hp
  have hx (i : Fin r) (_ : i ∈ univ) : 2+(W i+1) ≤ 2^2*(1+W i) := by omega
  refine (prod_le_prod' hx).trans ?_
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← pow_mul]
  refine (Nat.mul_le_mul_left _ hp).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  simp only [Nat.add_mul]
  omega

#print axioms count_widths
end Cyclic.Orders.NearFour.Exact.Periods
end
