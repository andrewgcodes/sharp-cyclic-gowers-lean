import OrdersDropNearFourDualTent

/-! Polynomially many radial increments yield one at which widening
the tent costs at most a factor two in squared mass. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric.Dual
open Finset MeasureTheory Module UnitAddTorus Denom.Scalar
open Sharp (Torus haar Z)
open Filter
open scoped Classical BigOperators RealInnerProductSpace Topology ComplexConjugate
set_option autoImplicit false
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d : ℕ} {R r δ : ℝ}

def steps (d : ℕ) := 4 + (8*(d+1)+3)*d + 1

def pos (d : ℕ) := (4*(d+1)+1:ℕ)
abbrev Labels (d : ℕ) := Fin d → ↥(Icc (-(pos d:ℤ)) (pos d:ℤ))

lemma label_count (d : ℕ) : 16 * Fintype.card (Labels d) < 2^steps d := by
  have he : Fintype.card ↥(Icc (-(pos d:ℤ)) (pos d:ℤ)) = 8*(d+1)+3 := by
    rw [Fintype.card_coe,Int.card_Icc,pos]
    omega
  have h : 8*(d+1)+3 ≤ 2^(8*(d+1)+3) := Nat.lt_two_pow_self.le
  rw [Fintype.card_fun,Fintype.card_fin,he]
  refine lt_of_le_of_lt (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left h d)) ?_
  rw [←pow_mul,show 16=2^4 by decide,←pow_add]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

lemma cover (e : OrthonormalBasis (Fin d) ℝ E) (hr : 0 < r) :
    ∃ w : Labels d → E, ∀ z : E, ‖z‖ ≤ 2*r → ∃ i, ‖z-w i‖ ≤ r/2 := by
  let s : ℝ := r/(d+1:ℝ)
  have hs : 0 < s := by unfold s; positivity
  have he : (d+1:ℝ)*s = r := by unfold s; field_simp
  refine ⟨fun i => ∑ j, (s*(i j).val) • e j,fun z hz => ?_⟩
  let x := fun i => e.repr z i
  have hx (i) : |x i| ≤ 2*r := by
    rw [show x i = inner ℝ (e i) z from e.repr_apply_apply _ _]
    simpa only [e.norm_eq_one,one_mul] using
      (abs_real_inner_le_norm (e i) z).trans (by rw [e.norm_eq_one,one_mul];exact hz)
  have hy (i) : |x i / s| ≤ 2*(d+1:ℝ) := by
    rw [abs_div,abs_of_pos hs,div_le_iff₀ hs,mul_assoc,he]
    exact hx i
  let k := fun i => round (x i / s)
  have hk (i) : k i ∈ Icc (-(pos d:ℤ)) (pos d:ℤ) := by
    have h₁ := abs_le.mp (hy i)
    have h₂ : |x i / s - k i| ≤ 1/2 := abs_sub_round _
    have h₃ : |(k i:ℝ)| ≤ ↑(pos d) := by
      unfold pos
      push_cast
      rw [abs_le]
      constructor <;> linarith [abs_le.mp h₂,Nat.cast_nonneg (α:=ℝ) d]
    exact mem_Icc.mpr (abs_le.mp (by exact_mod_cast h₃ : |k i| ≤ (pos d:ℤ)))
  have ha (i) : |x i - s*k i| ≤ s/2 := by
    have h := mul_le_mul_of_nonneg_left (abs_sub_round (x i / s)) hs.le
    rw [show s * |x i / s - ↑(round (x i / s))| = |x i - s*k i| by
      rw [← abs_of_pos hs,←abs_mul,abs_of_pos hs,mul_sub,mul_div_cancel₀ _ hs.ne']] at h
    linarith
  refine ⟨fun i => ⟨k i,hk i⟩,?_⟩
  change ‖z - ∑ j, (s*k j) • e j‖ ≤ r/2
  conv_lhs => arg 1; lhs; rw [←e.sum_repr z]
  rw [←sum_sub_distrib]
  simp only [← sub_smul]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin d, s/2 := sum_le_sum fun i _ => by
      rw [norm_smul,e.norm_eq_one,mul_one,Real.norm_eq_abs]
      exact ha i
    _ ≤ r/2 := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; linarith

end Cyclic.Orders.NearFour.Metric.Dual
end
