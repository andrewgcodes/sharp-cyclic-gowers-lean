import OrdersDescentExactFourRound

/-! A fast chart uses one extra character per output of each of
two linear maps, irrespective of their coefficients. The auxiliary
carries are absorbed directly in the chosen lifts. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Fast
open Nil (integral)
open Guard
set_option autoImplicit false

abbrev Raw (a q : ℕ) := Vec a × Vec q × Vec q
abbrev size (a q : ℕ) := a + (q+q)
variable {a q : ℕ} (R : Vec a →ₗ[ℝ] Vec q) (D : Vec q →ₗ[ℝ] Vec q)

def twist : Raw a q ≃ₗ[ℝ] Raw a q where
  toFun x := (x.1, x.2.1 - rem R x.1, x.2.2 - rem D x.2.1 - rem ((whole D).comp R) x.1)
  invFun y := (y.1, y.2.1 + rem R y.1,
    y.2.2 + rem ((whole D).comp R) y.1 + rem D (y.2.1 + rem R y.1))
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,map_add,Prod.mk_add_mk]; congr 1; abel_nf
  map_smul' r x := by simp [smul_sub]

def flatten (a q : ℕ) : Raw a q ≃ₗ[ℝ] Vec (size a q) :=
  ((LinearEquiv.refl ℝ (Vec a)).prodCongr (pair q q)).trans (pair a (q+q))

def encode : Raw a q ≃ₗ[ℝ] Vec (size a q) := (twist R D).trans (flatten a q)

lemma flatten_norm (x : Raw a q) : ‖flatten a q x‖ = ‖x‖ := by
  change ‖pair a (q+q) (x.1,pair q q x.2)‖ = _
  rw [pair_norm,Prod.norm_def,Prod.norm_def x,pair_norm]

lemma flatten_int (x : Raw a q) : integral (flatten a q x) ↔
    integral x.1 ∧ integral x.2.1 ∧ integral x.2.2 := by
  change integral (pair a (q+q) (x.1,pair q q x.2)) ↔ _
  simp only [pair_int]

lemma encoded_int (x : Raw a q) : integral (encode R D x) ↔
    integral x.1 ∧ integral (x.2.1 - rem R x.1) ∧
      integral (x.2.2 - rem D x.2.1 - rem ((whole D).comp R) x.1) :=
  flatten_int (twist R D x)

def scale (a q : ℕ) : ℝ := 1 + a + q

lemma scale_one (a q : ℕ) : 1 ≤ scale a q := by
  unfold scale
  linarith [Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) q]

lemma encode_bound (x : Raw a q) : ‖encode R D x‖ ≤ scale a q * ‖x‖ := by
  have h₁ := norm_fst_le x
  have h₂ := (norm_fst_le x.2).trans (norm_snd_le x)
  have h₃ := (norm_snd_le x.2).trans (norm_snd_le x)
  have h₄ := (rem_bound R x.1).trans (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _))
  have h₅ := (rem_bound D x.2.1).trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))
  have h₆ := (rem_bound ((whole D).comp R) x.1).trans
    (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _))
  change ‖flatten a q (twist R D x)‖ ≤ _
  rw [flatten_norm,Prod.norm_def,Prod.norm_def]
  refine max_le (h₁.trans (le_mul_of_one_le_left (norm_nonneg _) (scale_one a q))) (max_le ?_ ?_)
  · exact (norm_sub_le x.2.1 (rem R x.1)).trans
      ((add_le_add h₂ h₄).trans (by unfold scale; nlinarith [norm_nonneg x]))
  refine (norm_sub_le (x.2.2 - rem D x.2.1) (rem ((whole D).comp R) x.1)).trans ?_
  exact (add_le_add ((norm_sub_le _ _).trans (add_le_add h₃ h₅)) h₆).trans_eq
    (by unfold scale; ring)

lemma untwist_bound (x : Raw a q) : ‖(twist R D).symm x‖ ≤ scale a q ^ 2 * ‖x‖ := by
  have hs := scale_one a q
  have hh := le_mul_of_one_le_left (norm_nonneg x) hs
  have h₁ := norm_fst_le x
  have h₂ := (norm_fst_le x.2).trans (norm_snd_le x)
  have h₃ := (norm_snd_le x.2).trans (norm_snd_le x)
  have hh' : (1 + (a:ℝ)) * ‖x‖ ≤ scale a q * ‖x‖ :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (norm_nonneg _)
  have h₄ (F : Vec a →ₗ[ℝ] Vec q) := (rem_bound F x.1).trans
    (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _))
  have h₅ : ‖x.2.1 + rem R x.1‖ ≤ scale a q * ‖x‖ := by
    exact (norm_add_le _ _).trans ((add_le_add h₂ (h₄ R)).trans (by linarith only [hh']))
  have h₆ := (rem_bound D _).trans (mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg _))
  have h₇ := le_mul_of_one_le_left (norm_nonneg x) (one_le_pow₀ hs (n:=2))
  have h₈ : scale a q * ‖x‖ ≤ scale a q ^ 2 * ‖x‖ :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hs (by decide)) (norm_nonneg _)
  rw [Prod.norm_def,Prod.norm_def]
  refine max_le (h₁.trans h₇) (max_le (h₅.trans h₈) ?_)
  refine (norm_add_le (x.2.2 + rem ((whole D).comp R) x.1) _).trans
    ((add_le_add ((norm_add_le _ _).trans (add_le_add h₃ (h₄ _))) h₆).trans ?_)
  rw [sq,mul_assoc]
  conv => rhs; lhs; unfold scale
  linarith only [hh, mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg a)]

lemma decode_bound (x : Vec (size a q)) :
    ‖(encode R D).symm x‖ ≤ scale a q ^ 2 * ‖x‖ := by
  refine (untwist_bound R D ((flatten a q).symm x)).trans_eq ?_
  rw [← flatten_norm ((flatten a q).symm x),LinearEquiv.apply_symm_apply]

/-- The character of the second round is obtained after multiplying
the unrounded reconstruction by the integer part of the dual. -/
def anchor : Vec a →ₗ[ℝ] Vec (size a q) :=
  (flatten a q).toLinearMap.comp ((LinearMap.id : Vec a →ₗ[ℝ] Vec a).prod
    ((whole R).prod (whole ((whole D).comp R))))

lemma anchor_int {x : Vec a} (hx : integral x) : integral (anchor R D x) :=
  (flatten_int _).mpr ⟨hx,whole_int _ hx,whole_int _ hx⟩

lemma congruent {x : Raw a q} (hω : integral (x.2.1 - R x.1))
    (hd : integral (x.2.2 - D x.2.1)) :
    integral (encode R D x - anchor R D x.1) := by
  change integral (flatten a q (twist R D x) -
    flatten a q (x.1,whole R x.1,whole ((whole D).comp R) x.1))
  rw [← map_sub,flatten_int]
  simp only [Prod.fst_sub,Prod.snd_sub,twist,LinearEquiv.coe_mk,LinearMap.coe_mk,
    AddHom.coe_mk,sub_self,rem,LinearMap.sub_apply]
  refine ⟨?_,?_,?_⟩
  · exact Nil.integral_zero
  · convert hω using 1; abel
  convert iadd hd (whole_int D hω) using 1
  rw [map_sub]
  simp only [LinearMap.comp_apply]
  abel

#print axioms encode_bound
#print axioms decode_bound
#print axioms congruent
end Cyclic.Orders.NearFour.Exact.Fast
end
