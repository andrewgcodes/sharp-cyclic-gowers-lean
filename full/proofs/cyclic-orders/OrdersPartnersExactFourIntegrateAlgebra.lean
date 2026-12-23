import OrdersPartnersExactFourIntegrateDefs
import OrdersFibreExactFour
import OrdersFibreNearFourDefs

noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Integration
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open Gowers
open Sharp (eps)
open ProductKernel (eps_antitone shift_bits)
open Control.Period (phase_norm)
variable {p d r L M n a : ℕ}
variable {U : Fin d → ZMod p} {A : Fin r → ZMod p} {b : Fin r → ℤ}

open Skew (carry left right total)

def Q (A : Fin r → ZMod p) (b : Fin r → ℤ) (x : ZMod p) :=
  center x * ∑ i, (b i : ℝ)*center (A i*x)

def offset (A : Fin r → ZMod p) (b : Fin r → ℤ) (z : ZMod p) : ℤ :=
  carry (total A b) z - ∑ i, carry (A i).val z * b i

def linear (A : Fin r → ZMod p) (b : Fin r → ℤ) (z y : ZMod p) :=
  (∑ i, (carry (b i) z:ℝ)*center (A i*y)) + (offset A b z:ℝ)*center y

def error (A : Fin r → ZMod p) (b : Fin r → ℤ) (z y : ZMod p) :=
  (∑ i, center ((b i : ZMod p)*z)*center (A i*y)) + center ((total A b : ZMod p)*z)*center y

variable [NeZero p]

lemma center_product (k : ℤ) (x : ZMod p) :
    center ((k:ZMod p)*x) = (k:ℝ)*center x - (carry k x:ℝ) := by
  let c := center ((k:ZMod p)*x)
  have hh : (↑((k:ℝ)*center x) : UnitAddCircle) = (↑c : UnitAddCircle) := by
    rw [← zsmul_eq_mul,AddCircle.coe_zsmul,center_circle,← map_zsmul,zsmul_eq_mul]
    exact (center_circle _).symm
  have hm : (↑((k:ℝ)*center x - c) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub,hh,sub_self]
  obtain ⟨m,h⟩ := (AddCircle.coe_eq_zero_iff 1).mp hm
  rw [zsmul_eq_mul,mul_one] at h
  have hi : carry k x = m := by
    apply round_eq_iff.mpr
    have h' := (round_eq_iff (x := (((k:ZMod p)*x).val:ℝ)/p)).mp rfl
    have hc : -(1/2) ≤ c ∧ c < 1/2 := by
      unfold c center
      rw [Set.mem_Ico] at h'
      constructor <;> linarith
    rw [Set.mem_Ico]
    constructor <;> linarith
  rw [hi]
  change c = _
  linarith

lemma e_int_center (k : ℤ) (x : ZMod p) : e ((k:ℝ) * center x) = chi k x := by
  rw [chi_center,center_product,sub_eq_add_neg,← Int.cast_neg,e_int]

lemma e_combo (s : Finset (Fin r)) (z : Fin r → ℤ) (A : Fin r → ZMod p) (x : ZMod p) :
    e (∑ i ∈ s, (z i:ℝ) * center (A i*x)) = chi (∑ i ∈ s, z i • A i) x := by
  induction s using Finset.induction_on with
  | empty => simp [chi,e]
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,phase_sum,e_int_center,ih]
    simp only [chi,add_mul,AddChar.map_add_eq_mul,zsmul_eq_mul,mul_assoc]

lemma e_linear (A : Fin r → ZMod p) (b : Fin r → ℤ) (z y : ZMod p) :
    e (linear A b z y) = chi (left A b z + right A b z) y := by
  rw [linear,phase_sum,e_combo univ (fun i => carry (b i) z),e_int_center]
  simp only [left,right,offset,Int.cast_sub,Int.cast_sum,Int.cast_mul,zsmul_eq_mul,
    chi,add_mul,AddChar.map_add_eq_mul]

lemma total_expansion (A : Fin r → ZMod p) (b : Fin r → ℤ) (z : ZMod p) :
    ∑ i, (b i:ℝ) * center (A i*z) =
      center ((total A b : ZMod p)*z) + (offset A b z:ℝ) := by
  have he (i) : center (A i*z) = ((A i).val:ℝ)*center z -
      (carry (A i).val z:ℝ) := by
    simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using center_product ((A i).val:ℤ) z
  rw [center_product,offset]
  simp only [he,total,Int.cast_sub,Int.cast_sum,Int.cast_mul,Int.cast_natCast,
    mul_sub,sum_sub_distrib,Finset.sum_mul]
  ring_nf
  simp only [mul_comm,mul_assoc]

lemma carry_double {δ : ℝ} {z : ZMod p} {i : ℤ}
    (hδ : δ ≤ 1/8) (hz : |center z| ≤ δ) (hi : |center ((i:ZMod p)*z)| ≤ δ) :
    carry i (2*z) = 2 * carry i z := by
  have hz' : center (2*z) = center z + center z := by
    rw [two_mul,center_add]
    exact (abs_add_le _ _).trans_lt (by linarith)
  have hi' : center ((i:ZMod p)*(2*z)) =
      center ((i:ZMod p)*z)+center ((i:ZMod p)*z) := by
    rw [two_mul,mul_add,center_add]
    exact (abs_add_le _ _).trans_lt (by linarith)
  rw [center_product,hz',center_product] at hi'
  have h' : (carry i (2*z):ℝ) = 2 * (carry i z:ℝ) := by linarith only [hi']
  exact_mod_cast h'

lemma left_double (hu : Skew.Contains U A b) {δ : ℝ} {z : ZMod p}
    (hz : Bohr U δ z) (hδ : δ ≤ 1/8) :
    left A b (2*z) = 2 * left A b z := by
  obtain ⟨i,hi⟩ := hu.one
  have h : |center z| ≤ δ := by simpa only [hi,one_mul] using hz i
  rw [left,left,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  obtain ⟨l,hl⟩ := hu.coeffs j
  rw [carry_double hδ h (by rw [← hl]; exact hz _),mul_smul,two_smul,two_mul]

#print axioms left_double
#print axioms e_linear

end Cyclic.Orders.NearFour.Exact.Integration
end
