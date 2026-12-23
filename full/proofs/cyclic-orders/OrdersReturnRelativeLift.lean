import OrdersFibreExactFourKernelDefs
import DenomExactBox
import ShortBasic

/-! Integer words for the common packet. Fix the ordinary representatives
of each column and append the modulus exactly once. A lift preserves the
original coefficients and uses only one bounded additional coefficient. -/
noncomputable section
namespace Cyclic.Orders.Relative
open Finset NearFour.Exact Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n d : ℕ} {U : Fin d → ZMod p}


def generators (U : Fin d → ZMod p) : Fin (d+1) → ℤ :=
  Fin.snoc (fun i => ((U i).val:ℤ)) (p:ℤ)

@[simp] theorem generators_castSucc (U : Fin d → ZMod p) (i : Fin d) :
    generators U i.castSucc = ((U i).val:ℤ) := Fin.snoc_castSucc _ _ _

@[simp] theorem generators_last (U : Fin d → ZMod p) :
    generators U (Fin.last d) = (p:ℤ) := Fin.snoc_last _ _

lemma coefficient_limit (hn : 2 ≤ n) (hd : d ≤ 2^n) :
    4 + d*2^n ≤ (2:ℕ)^(4*n) := by
  have he : d * 2^n ≤ (2:ℕ)^(n+n) := by rw [pow_add]; exact Nat.mul_le_mul_right _ hd
  have h₄ : 4 ≤ (2:ℕ)^(n+n) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ n+n)
  exact (Nat.add_le_add h₄ he).trans (by
    rw [← mul_two,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega))

variable [NeZero p]

theorem lift_word (hn : 2 ≤ n) (hd : d ≤ 2^n) {x : ℤ} (hx : x.natAbs ≤ 4*p)
    (z : Fin d → ℤ) (hz : ∀ i, (z i).natAbs ≤ 2^n)
    (he : (x : ZMod p) = ∑ i, z i • U i) :
    ∃ a : ℤ, a.natAbs ≤ 2^(4*n) ∧ x = (∑ i, z i * ((U i).val:ℤ)) + a*p := by
  let y := ∑ i, z i * ((U i).val:ℤ)
  have hzero : ((x-y : ℤ) : ZMod p) = 0 := by
    simp only [y,Int.cast_sub,Int.cast_sum,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,
      he,zsmul_eq_mul,sub_self]
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hzero
  refine ⟨a,?_,?_⟩
  · have hy : y.natAbs ≤ d * (2^n * p) := by
      refine Short.sum_bound _ (fun i => ?_)
      rw [Int.natAbs_mul,Int.natAbs_natCast]
      exact Nat.mul_le_mul (hz i) (ZMod.val_lt _).le
    have h := (Int.natAbs_sub_le x y).trans (Nat.add_le_add hx hy)
    rw [ha,Int.natAbs_mul,Int.natAbs_natCast,mul_comm p,← mul_assoc,← add_mul] at h
    exact (Nat.le_of_mul_le_mul_right h (NeZero.pos p)).trans (coefficient_limit hn hd)
  · change x = y + a*p
    rw [mul_comm a,← ha]
    abel

theorem lift_int (hn : 2 ≤ n) (hd : d ≤ 2^n) {x : ℤ}
    (hx : x.natAbs ≤ 4*p) (h : InBox U n (x : ZMod p)) :
    IBox (4*n) (generators U) x := by
  obtain ⟨z,hz,he⟩ := h
  obtain ⟨a,ha,he'⟩ := lift_word hn hd hx z hz he
  refine ⟨Fin.snoc z a,?_,?_⟩
  · intro i
    cases i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact ha
    | cast i =>
      rw [Fin.snoc_castSucc]
      exact (hz i).trans (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [ev,Fin.sum_univ_castSucc]
    simpa only [Fin.snoc_last,Fin.snoc_castSucc,generators_castSucc,generators_last,
      zsmul_eq_mul,Int.cast_id] using he'

lemma pair_bound (a b : ZMod p) : ((a.val:ℤ)-b.val).natAbs ≤ 2*p := by
  apply (Int.natAbs_sub_le _ _).trans
  rw [Int.natAbs_natCast,Int.natAbs_natCast,two_mul]
  exact Nat.add_le_add a.val_lt.le b.val_lt.le

theorem lift_four (hn : 2 ≤ n) (hd : d ≤ 2^n) {a b c e : ZMod p}
    (h : InBox U n (a-b-(c-e))) :
    IBox (4*n) (generators U) ((a.val:ℤ)-b.val-((c.val:ℤ)-e.val)) := by
  refine lift_int hn hd ?_ ?_
  · exact (Int.natAbs_sub_le _ _).trans
      ((Nat.add_le_add (pair_bound a b) (pair_bound c e)).trans (by omega))
  · simpa using h

theorem lift_packet (hn : 2 ≤ n) (hd : d ≤ 2^n) {ν ξ : ZMod p}
    (h : InBox U n (ν-ξ)) :
    IBox (4*n) (generators U) ((ν.val:ℤ)-ξ.val) := by
  exact lift_int hn hd ((pair_bound ν ξ).trans (by omega)) (by simpa using h)

theorem lift_centered (hn : 2 ≤ n) (hd : d ≤ 2^n) {ν ξ : ZMod p}
    (h : InBox U n (ν-ξ)) :
    ∃ z : Fin (d+1) → ℤ, (∀ i, (z i).natAbs ≤ 2^(4*n)) ∧
      (ν.val:ℤ) = ξ.val + ∑ i, z i * generators U i := by
  obtain ⟨z,hz,he⟩ := lift_packet hn hd h
  refine ⟨z,hz,?_⟩
  simpa only [ev,zsmul_eq_mul,Int.cast_id] using sub_eq_iff_eq_add'.mp he

#print axioms lift_word
#print axioms lift_four
#print axioms lift_packet
#print axioms lift_centered
end Cyclic.Orders.Relative
end
