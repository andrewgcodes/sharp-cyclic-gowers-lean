import OrdersCoefficientsUses

/-! Bit accounting for substitutions of bounded rational combinations.
The denominator is shared within one combination. -/
noncomputable section
namespace Cyclic.Orders.Coefficients.Uses
open Finset Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
variable {V : Type} [AddCommGroup V] {m n : ℕ} {D D' : Finset V} {x : V}

lemma weaken (hx : Uses m D x) (h : D ⊆ D') : Uses m D' x := hx.subset h
lemma mem (hx : x ∈ D) : Uses 1 D x := of_mem le_rfl hx

lemma sum {ι : Type} (s : Finset ι) {f : ι → V} (hf : ∀ i ∈ s, Uses m D (f i)) :
    Uses (s.card*(m+1)) D (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty];exact zero _ _
  | @insert i s hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi]
    exact ((hf i (mem_insert_self _ _)).add (ih fun j h => hf j
      (mem_insert_of_mem h))).mono (by rw [add_mul,one_mul];omega)

lemma zsmul (hx : Uses m D x) {a : ℤ} (ha : a.natAbs ≤ 2^n) :
    Uses (m+n) D (a • x) := by
  obtain ⟨d,hd,P,hP,q,z,hq,hq',hz,he⟩ := hx
  refine ⟨d,by omega,P,hP,q,fun i => a*z i,hq,hq'.trans (Nat.pow_le_pow_right
    (by decide) (Nat.le_add_right m n)),?_,?_⟩
  · intro i
    rw [Int.natAbs_mul,Nat.add_comm,pow_add]
    exact Nat.mul_le_mul ha (hz i)
  · rw [smul_comm,he,ev,smul_sum]
    simp only [ev,mul_smul]

lemma nsmul (hx : Uses m D x) {a : ℕ} (ha : a ≤ 2^n) :
    Uses (m+n) D (a • x) := by
  rw [← natCast_zsmul]
  exact hx.zsmul (by simpa using ha)

variable [Module ℚ V]

lemma div (hx : Uses m D x) {a : ℕ} (hpos : 0 < a) (ha : a ≤ 2^n) :
    Uses (m+n) D ((a:ℚ)⁻¹ • x) := by
  obtain ⟨d,hd,P,hP,q,z,hq,hq',hz,he⟩ := hx
  refine ⟨d,by omega,P,hP,q*a,z,Nat.mul_pos hq hpos,
    by rw [pow_add]; exact Nat.mul_le_mul hq' ha,
    fun i => (hz i).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right m n)),?_⟩
  rw [mul_smul,← Nat.cast_smul_eq_nsmul ℚ a,smul_inv_smul₀ (by positivity : (a:ℚ) ≠ 0),he]

lemma smul (hx : Uses m D x) {q : ℚ} (hq : Short.SmallRat (2^n) q) :
    Uses (m+n) D (q • x) := by
  obtain ⟨d,hd,P,hP,r,z,hr,hr',hz,he⟩ := hx
  refine ⟨d,by omega,P,hP,r*q.den,fun i => q.num*z i,Nat.mul_pos hr q.den_pos,
    by rw [pow_add]; exact Nat.mul_le_mul hr' hq.2,?_,?_⟩
  · intro i
    rw [Int.natAbs_mul,Nat.add_comm,pow_add]
    exact Nat.mul_le_mul hq.1 (hz i)
  · rw [mul_smul,← Nat.cast_smul_eq_nsmul ℚ q.den,← mul_smul,Rat.den_mul_eq_num,
      Int.cast_smul_eq_zsmul,smul_comm,he,ev,smul_sum]
    simp only [ev,mul_smul]

lemma bind (hx : Uses m D x) (h : ∀ v ∈ D, Uses n D' v) :
    Uses (m*(n+m+1)+m) D' x := by
  obtain ⟨d,hd,P,hP,r,z,hr,hr',hz,he⟩ := hx
  have hs := (sum univ (f:=fun i => z i • P i) fun i _ =>
    (h _ (hP i)).zsmul (hz i)).div hr hr'
  rw [card_univ,Fintype.card_fin,← ev,← he,← Nat.cast_smul_eq_nsmul ℚ r,
    inv_smul_smul₀ (by positivity : (r:ℚ) ≠ 0)] at hs
  exact hs.mono (by gcongr)

#print axioms smul
#print axioms bind
end Cyclic.Orders.Coefficients.Uses
end
