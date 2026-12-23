import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Factoring the quadratic forms used in radial normalization

A direct sum of the maps gives a factor in a larger Hilbert space. Its
range is isometric to the orthogonal complement of its kernel, so the
factor can be taken to act on the original space, even if singular.
-/
noncomputable section
namespace Cyclic.Control.Radial
open Module Finset
open scoped BigOperators RealInnerProductSpace
set_option autoImplicit false

variable {ι E F : Type} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

abbrev Family (ι E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  ι → (E →L[ℝ] E)

def mass (B : Family ι E) (x : E) := 𝔼 i, ‖B i x‖^2

omit [FiniteDimensional ℝ E] in
lemma mass_nonneg (B : Family ι E) (x : E) : 0 ≤ mass B x :=
  expect_nonneg fun _ _ => sq_nonneg _

omit [FiniteDimensional ℝ E] in
lemma mass_scale (B : Family ι E) (t : ℝ) (x : E) : mass (t • B) x = t^2 * mass B x := by
  simp only [mass,Pi.smul_apply,smul_apply,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs,mul_expect]

/-- Homogeneous form of the simultaneous inequalities. -/
structure Feasible (V : ι → Submodule ℝ E) (β t : ℝ) (B : Family ι E) : Prop where
  vanish : ∀ i, ∀ x ∈ (V i)ᗮ, B i x = 0
  bound : ∀ i x, β * ‖B i x‖^2 ≤ t^2 * ‖x‖^2 + mass B x

variable {V : ι → Submodule ℝ E} {β t : ℝ} {B : Family ι E}

omit [FiniteDimensional ℝ E] in
lemma Feasible.smul (h : Feasible V β t B) (c : ℝ) : Feasible V β (c*t) (c • B) := by
  constructor
  · intro i x hx
    simp only [Pi.smul_apply,smul_apply,h.vanish i x hx,smul_zero]
  intro i x
  rw [mass_scale,Pi.smul_apply,smul_apply,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs,mul_pow,mul_left_comm β, mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left (h.bound i x) (sq_nonneg c)

lemma compress (L : E →ₗ[ℝ] F) :
    ∃ A : E →ₗ[ℝ] E, ∀ x, ‖A x‖ = ‖L x‖ := by
  have h : finrank ℝ (LinearMap.range L) = finrank ℝ (LinearMap.ker L)ᗮ := by
    have := L.finrank_range_add_finrank_ker
    have := (LinearMap.ker L).finrank_add_finrank_orthogonal
    omega
  let u := (stdOrthonormalBasis ℝ (LinearMap.range L)).equiv
    (stdOrthonormalBasis ℝ (LinearMap.ker L)ᗮ) (finCongr h)
  let J := (LinearMap.ker L)ᗮ.subtypeₗᵢ.comp u.toLinearIsometry
  refine ⟨J.toLinearMap.comp L.rangeRestrict,fun x => ?_⟩
  exact J.norm_map (L.rangeRestrict x)

def stack (B : Family ι E) (t : ℝ) : E →ₗ[ℝ] PiLp 2 (fun _ : Option ι => E) where
  toFun x := WithLp.toLp 2 fun
    | none => t • x
    | some i => Real.sqrt (Fintype.card ι : ℝ)⁻¹ • B i x
  map_add' x y := by
    ext i
    cases i <;> simp [smul_add]
  map_smul' a x := by
    ext i
    cases i <;> simp [smul_comm a]

omit [FiniteDimensional ℝ E] in
lemma stack_norm (B : Family ι E) (t : ℝ) (x : E) :
    ‖stack B t x‖^2 = t^2 * ‖x‖^2 + mass B x := by
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_option]
  simp only [stack,LinearMap.coe_mk,AddHom.coe_mk,PiLp.toLp_apply,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by positivity : 0 ≤ (Fintype.card ι : ℝ)⁻¹),
    ← Finset.mul_sum,mass,Fintype.expect_eq_sum_div_card,div_eq_inv_mul]

theorem factor (B : Family ι E) (t : ℝ) (hβ : 0 < β) :
    ∃ A : E →ₗ[ℝ] E, ∀ x, β * ‖A x‖^2 = t^2 * ‖x‖^2 + mass B x := by
  obtain ⟨L,hL⟩ := compress (stack B t)
  refine ⟨Real.sqrt β⁻¹ • L,fun x => ?_⟩
  rw [LinearMap.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (by positivity),← mul_assoc,mul_inv_cancel₀ hβ.ne',one_mul,hL,stack_norm]

#print axioms compress
#print axioms factor
end Cyclic.Control.Radial
