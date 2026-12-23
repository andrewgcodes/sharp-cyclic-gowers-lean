import OrdersApexExactFourFinish
import OrdersBracketExactFourResidual

/-! Opening the two scalar equations. Only the readout is divided by
the common multiplier. The hidden coordinates have genuine integral
discrepancies with the new separately affine forms. -/
noncomputable section
namespace Cyclic.Orders.Relative
open Finset
open NearFour (Vec BiAffine)
open NearFour.Exact
open scoped Classical
set_option autoImplicit false
variable {n d s r m D : ℕ}

def Tube (n D : ℕ) (A : Vec d) (C : Vec s) (B : Fin s → Vec d) (P : BiAffine r m)
    (Q : Fin d → BiAffine r m) (R : Fin s → BiAffine r m) (x : Vec r) (y : Vec m) (ξ : ℝ) :=
  ∃ (e : Vec d) (u : Vec s),
    (∀ j, |e j| ≤ (2:ℝ)^n) ∧ (∀ i, |u i| ≤ (2:ℝ)^n) ∧
    (∀ j, ∃ z : ℤ, e j - (Q j).eval x y = z) ∧
    (∀ i, ∃ z : ℤ, u i - ((R i).eval x y + ∑ j, B i j * e j) = z) ∧
    (D:ℝ)*ξ = P.eval x y + (∑ j, A j * e j) + ∑ i, C i * u i

def Opened (n : ℕ) (U : Vec d) (P : BiAffine r m) (Q : Fin d → BiAffine r m)
    (x : Vec r) (y : Vec m) (ξ : ℝ) :=
  ∃ e : Vec d, (∀ j, |e j| ≤ (2:ℝ)^n) ∧
    (∀ j, ∃ z : ℤ, e j - (Q j).eval x y = z) ∧
    ξ = P.eval x y + ∑ j, U j * e j

namespace Opening

def adjust (b e : Vec d) (u : ℝ) := u - ∑ j, (b j - round (b j)) * e j

def row (b : Vec d) (Q : Fin d → BiAffine r m) (R : BiAffine r m) :=
  Rechart.addScaled R (Pivot.combine (fun j => (round (b j):ℝ)) Q) 1

def corrected (A : Vec d) (C : Vec s) (B : Fin s → Vec d) : Vec d :=
  fun j => A j + ∑ i, C i * (B i j - round (B i j))

def scale (D : ℕ) (P : BiAffine r m) : BiAffine r m :=
  ⟨(D:ℝ)⁻¹ * P.const,(D:ℝ)⁻¹ • P.left,(D:ℝ)⁻¹ • P.right,(D:ℝ)⁻¹ • P.bil⟩

lemma eval_scale (D : ℕ) (P : BiAffine r m) (x : Vec r) (y : Vec m) :
    (scale D P).eval x y = (D:ℝ)⁻¹ * P.eval x y := by
  simp only [scale,BiAffine.eval,LinearMap.smul_apply,smul_eq_mul,mul_add]

lemma adjust_bound (hd : d ≤ 2^n) (b : Vec d) {e : Vec d} {u : ℝ}
    (he : ∀ j, |e j| ≤ (2:ℝ)^n) (hu : |u| ≤ (2:ℝ)^n) :
    |adjust b e u| ≤ (2:ℝ)^(2*n+1) := by
  have h (j : Fin d) (_ : j ∈ univ) : |(b j - round (b j)) * e j| ≤ (2:ℝ)^n := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((abs_sub_round _).trans (by norm_num))).trans
      (he j)
  have hb := (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hb
  have ht : (d:ℝ) ≤ 2^n := by exact_mod_cast hd
  have hh : (2:ℝ)^n ≤ 2^(2*n) := pow_le_pow_right₀ (by norm_num) (by omega)
  refine (abs_sub _ _).trans (add_le_add (hu.trans hh) ?_ |>.trans_eq
    (show (2:ℝ)^(2*n)+2^(2*n) = 2^(2*n+1) by rw [pow_succ,mul_two]))
  rw [two_mul,pow_add]
  exact hb.trans (mul_le_mul_of_nonneg_right ht (by positivity))

lemma adjust_congr {Q : Fin d → BiAffine r m} {R : BiAffine r m} {b e : Vec d}
    {u : ℝ} {x : Vec r} {y : Vec m} (he : ∀ j, ∃ z : ℤ, e j - (Q j).eval x y = z)
    (hu : ∃ z : ℤ, u - (R.eval x y + ∑ j, b j * e j) = z) :
    ∃ z : ℤ, adjust b e u - (row b Q R).eval x y = z := by
  choose z hz using he
  obtain ⟨a,ha⟩ := hu
  refine ⟨a + ∑ j, round (b j)*z j,?_⟩
  simp only [adjust,row,Rechart.eval_addScaled,Pivot.eval_combine,one_mul,Int.cast_add,
    Int.cast_sum,Int.cast_mul,← ha,← hz,sub_mul,mul_sub,sum_sub_distrib]
  ring

lemma restore (A : Vec d) (C : Vec s) (B : Fin s → Vec d) (e : Vec d) (u : Vec s) :
    (∑ j, A j * e j) + (∑ i, C i * u i) =
      (∑ j, corrected A C B j * e j) + ∑ i, C i * adjust (B i) e (u i) := by
  let M (i j) := B i j - round (B i j)
  change _ = (∑ j, (A j + ∑ i, C i * M i j) * e j) +
    ∑ i, C i * (u i - ∑ j, M i j * e j)
  simp only [add_mul,sum_mul,mul_sub,mul_sum,sum_add_distrib,sum_sub_distrib,mul_assoc]
  rw [sum_comm (s := (univ : Finset (Fin d))) (t := (univ : Finset (Fin s)))]
  abel

end Opening
open Opening

theorem open_tube (hd : d ≤ 2^n) (hD : 1 ≤ D)
    (A : Vec d) (C : Vec s) (B : Fin s → Vec d) (P : BiAffine r m)
    (Q : Fin d → BiAffine r m) (R : Fin s → BiAffine r m) :
    ∃ (U : Vec (d+s)) (P' : BiAffine r m) (Q' : Fin (d+s) → BiAffine r m),
      ∀ x y ξ, Tube n D A C B P Q R x y ξ → Opened (2*n+1) U P' Q' x y ξ := by
  let V := Fin.append (corrected A C B) C
  refine ⟨fun i => (D:ℝ)⁻¹ * V i,scale D P,Fin.append Q (fun i => row (B i) Q (R i)),?_⟩
  rintro x y ξ ⟨e,u,hb,hu,hq,hr,he⟩
  let v := fun i => adjust (B i) e (u i)
  refine ⟨Fin.append e v,?_,?_,?_⟩
  · intro i
    cases i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact (hb i).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    | right i =>
      rw [Fin.append_right]
      exact adjust_bound hd _ hb (hu i)
  · intro i
    cases i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using hq i
    | right i => simpa only [Fin.append_right] using adjust_congr hq (hr i)
  have hD' : (D:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hh : (D:ℝ)*ξ = P.eval x y + ∑ i, V i * Fin.append e v i := by
    rw [he,add_assoc,restore A C B,Fin.sum_univ_add]
    simp only [V,v,Fin.append_left,Fin.append_right]
  simp only [eval_scale,mul_assoc,← mul_sum,← mul_add,← hh,inv_mul_cancel_left₀ hD']

#print axioms open_tube
end Cyclic.Orders.Relative
end
