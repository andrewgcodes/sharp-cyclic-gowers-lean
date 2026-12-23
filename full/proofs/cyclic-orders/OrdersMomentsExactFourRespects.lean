import OrdersMomentsExactFourSaturation
import OrdersPartnersExactFourIntegrateAlgebra

/-! Despite the unbounded integer coefficients, the skew map preserves
all integral relations among the scaled centered lifts. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Module Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

namespace Skew
variable {p r d : ℕ} [NeZero p] {U : Fin d → ZMod p} {A : Fin r → ZMod p} {b : Fin r → ℤ}

def skew (A : Fin r → ZMod p) (b : Fin r → ℤ) (x : ZMod p) :=
  left A b x - right A b x

def linCarry (i j : Fin d) (a : ℤ) : (Fin d → ℤ) →ₗ[ℤ] ℤ where
  toFun z := a*z i - z j
  map_add' := by intros; simp [mul_add]; ring
  map_smul' := by intros; simp; ring

lemma carry_eval {i j : Fin d} {a : ℤ} (hi : U i = 1) (hj : U j = a) (x : ZMod p) :
    linCarry i j a (gridLift U x) = p * carry a x := by
  apply Int.cast_injective (α := ℝ)
  simp only [linCarry,LinearMap.coe_mk,AddHom.coe_mk,gridLift,hi,hj,one_mul,
    Int.cast_sub,Int.cast_mul,rep_real,Integration.center_product,Int.cast_natCast]
  ring

lemma respects_of_form {M : ZMod p → ZMod p} (f : (Fin d → ℤ) →ₗ[ℤ] ℤ)
    (h : ∀ x, ∃ z : ℤ, f (gridLift U x) = p*z ∧ (z:ZMod p) = M x) :
    Respects U M := by
  let Γ : Submodule ℤ ((Fin d → ℤ) × ZMod p) :=
    { carrier := {w | ∃ m : ℤ, f w.1 = p*m ∧ (m:ZMod p) = w.2}
      zero_mem' := ⟨0,by simp⟩
      add_mem' := by
        rintro x y ⟨u,hu,hx⟩ ⟨v,hv,hy⟩
        exact ⟨u+v,by simp [hu,hv,hx,hy,mul_add]⟩
      smul_mem' := by
        rintro n x ⟨u,hu,hx⟩
        refine ⟨n*u,?_,?_⟩
        · change f (n • x.1) = _
          rw [map_smul,hu,smul_eq_mul];ring
        · simp [hx,zsmul_eq_mul] }
  refine ⟨Γ,h,?_⟩
  rintro y ⟨m,hm,hy⟩
  change f 0 = _ at hm
  rw [map_zero,eq_comm,mul_eq_zero] at hm
  have he := hm.resolve_left (by exact_mod_cast NeZero.ne p)
  simpa [he] using hy.symm

theorem Contains.respects (h : Contains U A b) : Respects U (skew A b) := by
  obtain ⟨i,hi⟩ := h.one
  obtain ⟨j,hj⟩ := h.sum
  choose l hl using h.freqs
  choose m hm using h.coeffs
  let f := (∑ t, ((A t).val:ℤ) • linCarry i (m t) (b t)) -
    (linCarry i j (total A b) - ∑ t, b t • linCarry i (l t) (A t).val)
  apply respects_of_form f
  intro x
  have h₁ (t) : U (l t) = (((A t).val:ℤ):ZMod p) := by simp [hl]
  refine ⟨(∑ t, ((A t).val:ℤ) * carry (b t) x) -
    (carry (total A b) x - ∑ t, b t * carry (A t).val x),?_,?_⟩
  · simp only [f,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
      carry_eval hi hj,carry_eval hi (hm _),carry_eval hi (h₁ _),mul_sub,mul_sum]
    simp only [mul_left_comm]
  · simp only [skew,left,right,Int.cast_sub,Int.cast_sum,Int.cast_mul,Int.cast_natCast,
      ZMod.natCast_zmod_val,zsmul_eq_mul,mul_comm]

#print axioms Contains.respects
end Skew
end Cyclic.Orders.NearFour.Exact
end
