import NetworkCommonTags

noncomputable section
open Finset
open scoped Classical
namespace Cyclic.Network
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {n d k : ℕ}

open scoped Pointwise
open Cube (len values defects)
namespace Common
variable {A : Finset V} {e m : ℕ} {K : ℝ}

variable {f : H → Vec e} (p : Short.Pivot f (radius n))

def residual (b : H → Vec d) (x : H) : Vec d :=
  fun j => (p.D : ℤ) * b x j - ∑ i, p.coeff (f x) i * b (p.row i) j

def remainder (Y : H → V) (x : H) :=
  p.D • Y x - ∑ i, p.coeff (f x) i • Y (p.row i)

omit [AddCommGroup H] [Fintype H] in
lemma det_le (hn : 2 ≤ n) (he : e ≤ n) : p.D ≤ minor n :=
  p.D_le.trans (Short.height_le_bound.trans (minor_bound hn he))

omit [AddCommGroup H] [Fintype H] in
lemma coeff_le (hn : 2 ≤ n) (he : e ≤ n) (x : H) : Small (minor n) (p.coeff (f x)) :=
  fun i => (p.coeff_le _ (p.entries x) i).trans (minor_bound hn he)

omit [AddCommGroup H] [Fintype H] in
lemma residual_small (hn : 2 ≤ n) (he : e ≤ n)
    {b : H → Vec d} (hb : ∀ x, Small (radius n) (b x)) (x : H) :
    Small (2^(n^16)) (residual p b x) := by
  intro j
  unfold residual
  apply (Int.natAbs_sub_le _ _).trans
  apply le_trans _ (coeff_bound hn)
  apply Nat.add_le_add
  · rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul (det_le p hn he) (hb x j)
  · apply le_trans _ (Nat.mul_le_mul_right _ (p.le.trans he))
    apply Short.sum_bound
    intro i
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (coeff_le p hn he x i) (hb _ _)

omit [AddCommGroup H] [Fintype H] in
lemma residual_eval {b : H → Vec d} {U : Fin d → V} {Y : H → V}
    (hy : ∀ x, Y x = ev U (b x)) (x : H) :
    ev U (residual p b x) = remainder p Y x := by
  unfold residual remainder
  change ev U ((fun j => (p.D:ℤ) * b x j) -
    (fun j => ∑ i, p.coeff (f x) i * b (p.row i) j)) = _
  rw [ev_sub,eval_sum U (p.coeff (f x)) (fun i => b (p.row i))]
  simp only [hy,ev,smul_sum,mul_smul,Nat.cast_smul_eq_nsmul]

omit [AddCommGroup H] [Fintype H] in
lemma remainder_mem (hn : 2 ≤ n) (he : e ≤ n) {Y : H → V}
    (hy : ∀ y, Y y ∈ A-A) (x : H) : remainder p Y x ∈ alphabet A n := by
  have h₁ := atom_mem (show (p.D:ℤ).natAbs ≤ minor n by
    rw [Int.natAbs_natCast]; exact det_le p hn he) (hy x)
  rw [Nat.cast_smul_eq_nsmul] at h₁
  have h₂ := comb_mem (p.le.trans he) _ (coeff_le p hn he x)
    (fun i => Y (p.row i)) (fun _ => hy _)
  unfold alphabet remainder
  rw [add_comm n 1]
  exact Cube.voc_sub (Cube.vocab_mem h₁) h₂

omit [AddCommGroup H] [Fintype H] in
lemma cancel {X Y Z : H → V} {G : Fin e → V}
    (h : ∀ x, X x + Y x - Z x = ev G (f x)) (x : H) :
    remainder p X x + remainder p Y x - remainder p Z x = 0 := by
  have he := reconstruct G (p.coeff (f x)) (fun i => f (p.row i)) (f x) (p.reconstruct_row x)
  simp only [← h,smul_sub,smul_add,sum_sub_distrib,sum_add_distrib] at he
  unfold remainder
  rw [show p.D • X x - (∑ i, p.coeff (f x) i • X (p.row i)) +
      (p.D • Y x - ∑ i, p.coeff (f x) i • Y (p.row i)) -
      (p.D • Z x - ∑ i, p.coeff (f x) i • Z (p.row i)) =
      (p.D • X x + p.D • Y x - p.D • Z x) -
      ((∑ i, p.coeff (f x) i • X (p.row i)) + (∑ i, p.coeff (f x) i • Y (p.row i)) -
      (∑ i, p.coeff (f x) i • Z (p.row i))) by abel,he,sub_self]

variable [Module ℚ V]

def readout (Y : H → V) (j : Fin e) : V :=
  (p.D:ℚ)⁻¹ • ∑ i, p.C j i • Y (p.row i)

omit [AddCommGroup H] [Fintype H] in
lemma readout_mem (hn : 2 ≤ n) (he : e ≤ n) {Y : H → V} (hy : ∀ y, Y y ∈ A-A)
    (j : Fin e) : readout p Y j ∈ columns A n :=
  col_mem (det_le p hn he) (comb_mem (p.le.trans he) (fun i => p.C j i)
    (fun i => (p.C_le j i).trans (Short.height_le_bound.trans (minor_bound hn he)))
    (fun i => Y (p.row i)) (fun _ => hy _))

omit [AddCommGroup H] [Fintype H] in
lemma scaled_readout (Y : H → V) (j : Fin e) :
    p.D • readout p Y j = ∑ i, p.C j i • Y (p.row i) := by
  rw [readout,← Nat.cast_smul_eq_nsmul ℚ,smul_inv_smul₀ (Nat.cast_ne_zero.mpr p.D_pos.ne')]

omit [AddCommGroup H] [Fintype H] in
lemma readout_eval (Y : H → V) (c : Vec e) :
    p.D • ev (readout p Y) c = ∑ i, p.coeff c i • Y (p.row i) := by
  simp only [ev,smul_sum,smul_comm p.D,scaled_readout,Short.Pivot.coeff_apply,
    sum_smul,mul_smul]
  rw [sum_comm]

omit [AddCommGroup H] [Fintype H] in
lemma readout_eq (Y : H → V) (x : H) :
    p.D • (Y x - ev (readout p Y) (f x)) = remainder p Y x := by
  rw [smul_sub,readout_eval,remainder]

#print axioms cancel
#print axioms readout_eq
#print axioms readout_mem

end Common
end Cyclic.Network
end
