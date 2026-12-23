import OrdersRectifyCharge
import Mathlib.RingTheory.PrincipalIdealDomain

/-! A single Bézout combination of the multipliers whose
defect vanishes with high probability. Its size is charged
by detecting the divisors of the pointwise order. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rectify
open Finset
open Cube (pr)
open Cyclic.Orders.Coefficients (weight log_superset weight_nn avg_sum_finset)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I X G : Type} [Fintype I] [Nonempty I] [AddCommGroup G] {D Q : ℕ}

def good (e : I → G) (n : ℕ) := pr (fun i => n • e i ≠ 0) ≤ 1/100

omit [Fintype I] [Nonempty I] in
lemma order_le (e : I → G) (h : ∀ i, TorsionAt Q (e i)) (i : I) :
    1 ≤ addOrderOf (e i) ∧ addOrderOf (e i) ≤ Q := by
  obtain ⟨m,hm,hq,he⟩ := h i
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr he
  exact ⟨Nat.pos_of_dvd_of_pos hd hm,(Nat.le_of_dvd hm hd).trans hq⟩

def successful (e : I → G) (Q : ℕ) :=
  (Icc 1 Q.factorial).filter (good e)

theorem least (e : I → G) (h : ∀ i, TorsionAt Q (e i)) :
    ∃ (m : ℕ) (z : ℕ → ℤ), 1 ≤ m ∧ m ≤ Q^100 ∧
      (m:ℤ) = ∑ i ∈ successful e Q, z i * (i:ℤ) := by
  let F := successful e Q
  have hm (i) : addOrderOf (e i) ∣ Q.factorial :=
    Nat.dvd_factorial (order_le e h i).1 (order_le e h i).2
  have hF (t : ℕ) (ht : good e t) : Nat.gcd t Q.factorial ∈ F := by
    have hp := Nat.factorial_pos Q
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_right _ hp,
      Nat.gcd_le_right _ hp⟩,?_⟩
    apply le_trans _ ht
    apply Cube.pr_mono
    intro i hi he
    exact hi (addOrderOf_dvd_iff_nsmul_eq_zero.mp
      (Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr he) (hm _)))
  have hg : good e 0 := by simp [good,pr,Law.probability]
  let D := F.gcd fun i => (i:ℤ)
  have ht (t) (h : good e t) : D.natAbs ∣ t := by
    have h₀ : D ∣ ((Nat.gcd t Q.factorial : ℕ):ℤ) :=
      Finset.gcd_dvd (hF t h)
    have h₁ := Int.natAbs_dvd_natAbs.mpr h₀
    rw [Int.natAbs_natCast] at h₁
    exact h₁.trans (Nat.gcd_dvd_left ..)
  have hd : D.natAbs ≠ 0 := by
    have he : D ∣ ((Nat.gcd 0 Q.factorial : ℕ):ℤ) := Finset.gcd_dvd (hF 0 hg)
    rw [Nat.gcd_zero_left] at he
    exact Int.natAbs_ne_zero.mpr (ne_zero_of_dvd_ne_zero
      (Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero Q)) he)
  have hc := charge _ (order_le e h) hd 100 (by decide)
    (fun t h' => by
      simp only [addOrderOf_dvd_iff_nsmul_eq_zero]
      exact (not_le.mp (mt (ht t) h')).le)
  obtain ⟨z,hz⟩ := Finset.gcd_eq_sum_mul F (fun i => (i:ℤ))
  have he : (D.natAbs:ℤ) = D.sign * D := by rw [Int.sign_mul_self]
  refine ⟨D.natAbs,fun i => D.sign * z i,Nat.pos_of_ne_zero hd,hc,?_⟩
  rw [he,show D = ∑ i ∈ F, (i:ℤ)*z i from hz,mul_sum]
  exact sum_congr rfl fun i _ => by ring

#print axioms least
end Cyclic.Orders.Joint.Rectify
end
