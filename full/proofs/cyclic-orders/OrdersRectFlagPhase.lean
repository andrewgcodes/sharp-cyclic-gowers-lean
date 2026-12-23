import OrdersRectFlagExpand
import OrdersRectFlagDefs
import OrdersPartnersExactFourIntegrateAlgebra

/-! On the coherent tuples the forward difference is evaluated at the
base lift plus its chosen integer vector. Rounding only the base-lift
factor leaves an entirely arbitrary linear tilt on those integers. -/
noncomputable section
namespace Cyclic.Orders.Flag.Coherence
open Finset Gowers NearFour NearFour.Exact
open Sharp (Z Grid phase)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {m M p r B : ℕ} {I : Type} {c : ℝ} {U : Fin m → ZMod p}
  {j : Word r → ZMod p → ℝ} {ρ : ZMod p → I → ℝ} {v : I → Z m}
  {D : Word r → Z m} {h : X p r} {y : Fin r → Vec m} {C : Vec m → ℝ}
  {L : Vec m →ₗ[ℝ] ℝ}

def slope (L : Vec m →ₗ[ℝ] ℝ) (i : Fin m) := L (Pi.single i 1)

lemma slope_eval (L : Vec m →ₗ[ℝ] ℝ) (x : Vec m) :
    (∑ i, slope L i * x i) = L x := by
  have h : ∑ i, x i • (Pi.single i 1 : Vec m) = x := by
    simp only [←Pi.single_smul',smul_eq_mul,mul_one,univ_sum_single]
  simpa only [map_sum,map_smul,smul_eq_mul,mul_comm,slope] using congrArg L h

def residue (U : Fin m → ZMod p) (L : Vec m →ₗ[ℝ] ℝ) (x : ZMod p) : ℝ :=
  -∑ i, (slope L i - (round (slope L i):ℝ))*center (U i*x)

def tilt (L : Vec m →ₗ[ℝ] ℝ) : Z m →+ ℝ :=
  AddMonoidHom.mk' (fun z => L (realDigit z)) (by
    intro z w
    rw [←map_add]
    exact congrArg L (funext fun i => Int.cast_add (z i) (w i)))

lemma remove [NeZero p] (U : Fin m → ZMod p) (L : Vec m →ₗ[ℝ] ℝ)
    (c : ℝ) (x : ZMod p) (z : Z m) :
    e (-c) * chi (-(rounded U L)) x * e (residue U L x) *
        e (c + L (centered U x + realDigit z)) = e (tilt L z) := by
  have h : chi (-(rounded U L)) x =
      e (-(∑ i, (round (slope L i) : ℝ) * center (U i*x))) := by
    rw [chi_neg_left,e_neg,Integration.e_combo]
    rfl
  rw [h,←phase_sum,←phase_sum,←phase_sum]
  apply congrArg e
  rw [residue,map_add,← slope_eval L (centered U x)]
  simp only [centered,sub_mul,sum_sub_distrib]
  change _ = L (realDigit z)
  ring

def Aligned (U : Fin m → ZMod p) (j : Word r → ZMod p → ℝ)
    (h : X p r) (y : Fin r → Vec m) (D : Word r → Z m) :=
  ∀ x, (∀ w, j w (vertex h x w) ≠ 0) → ∀ w i,
    (D w i:ℝ) = centered U x i + (∑ l ∈ w, y l i) - centered U (vertex h x w) i

def Identity (C : Vec m → ℝ) (y : Fin r → Vec m) (L : Vec m →ₗ[ℝ] ℝ) (c : ℝ) :=
  ∀ x, (∑ w : Word r, (-1:ℝ)^(r-w.card) * C (x + ∑ i ∈ w, y i)) = c + L x

lemma exponent_eq (ha : Aligned U j h y D) (he : Identity C y L c)
    (x : ZMod p) (σ : Word r → I) (hm : mass j v ρ D h x σ ≠ 0) :
    exponent U C v h x σ = c + L (centered U x + realDigit (v (σ ∅))) := by
  unfold mass at hm
  split at hm
  case isFalse => exact (hm rfl).elim
  case isTrue hc =>
    have hpatch : ∀ w, j w (vertex h x w) ≠ 0 := by
      intro w hw
      apply hm
      exact prod_eq_zero (mem_univ w) (by rw [hw,zero_mul])
    rw [exponent,←he]
    apply sum_congr rfl
    intro w _
    congr 2
    funext i
    have hz : v (σ w) i - v (σ ∅) i = D w i := congrFun (hc w) i
    have hcast := congrArg (Int.cast (R := ℝ)) hz
    rw [Int.cast_sub,ha x hpatch w i] at hcast
    simp only [Pi.add_apply,Finset.sum_apply,realDigit]
    linarith only [hcast]

variable [Fintype I] [NeZero M] [NeZero p]

def correction (U : Fin m → ZMod p) (L : Vec m →ₗ[ℝ] ℝ) (c : ℝ) (D : Word r → Z m)
    (β : Beta M m r) (x : ZMod p) : ℂ :=
  e (-c) * weight D β * chi (-(rounded U L)) x * e (residue U L x)

theorem exact_mean (ha : Aligned U j h y D) (he : Identity C y L c)
    (hv : ∀ i k, (v i k).natAbs ≤ B) (hD : ∀ w i, (D w i).natAbs ≤ B) (hM : 4*B < M)
    (θ : Grid M m) (x : ZMod p) :
    (𝔼 β : Beta M m r, correction U L c D β x * corner (gauge U C j v ρ (θ,β)) h x) =
      ∑ σ : Word r → I, (mass j v ρ D h x σ:ℂ) *
        (phase (v (σ ∅)) θ * e (tilt L (v (σ ∅)))) := by
  let a := e (-c) * chi (-(rounded U L)) x * e (residue U L x)
  have hfactor (β : Beta M m r) : correction U L c D β x *
      corner (gauge U C j v ρ (θ,β)) h x =
      a * (weight D β * corner (gauge U C j v ρ (θ,β)) h x) := by
    unfold correction a
    ring
  simp only [hfactor,←mul_expect]
  rw [expand_mean U C j v ρ θ D hv hD hM h x,mul_sum]
  apply sum_congr rfl
  intro σ _
  by_cases hm : mass j v ρ D h x σ = 0
  · simp only [hm,Complex.ofReal_zero,zero_mul,mul_zero]
  rw [exponent_eq ha he x σ hm,←remove U L c x]
  unfold a
  ring

#print axioms exact_mean
end Cyclic.Orders.Flag.Coherence
end
