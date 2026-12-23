import OrdersReturnNearFourUnary

/-! Test one whole argument on each short axis before taking the
signed sum. The word bound is independent of the size of the axes. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Sharp
open Cube (pr pr_mono)
open scoped Classical BigOperators
set_option autoImplicit false
namespace PairProof
variable {n l j r s m d p b t e k A C L : ℕ}
variable {H X Y V : Type}

open Denom.Exact (IBox)
variable [NeZero p] {Y : ZMod p → Vec r} {U : Vec d}
  {B : AxisFamily n Y} {s : Slot p j}

def signedWords (l : Fin m → ℤ) (u : Fin m → W p) : W p := ∑ i, (l i).sign • u i

lemma signed_length (hm : m ≤ n) (l : Fin m → ℤ) (u : Fin m → W p)
    (hu : ∀ i, (u i).length ≤ 2^n) : (signedWords l u).length ≤ 2^(n+n) := by
  apply (Formal.length_sum _ _).trans
  refine (sum_le_sum (g := fun _ => 2^n) ?_).trans ?_
  · intro i _
    rw [Formal.length_zsmul,Int.natAbs_sign]
    split
    · simp
    · rw [one_mul]; exact hu i
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,pow_add]
  exact Nat.mul_le_mul_right _ (hm.trans Nat.lt_two_pow_self.le)

omit [NeZero p] in
lemma signed_valid {tag : ZMod p → X} (l : Fin m → ℤ) {u : Fin m → W p}
    (hu : ∀ i, (u i).Valid tag) : (signedWords l u).Valid tag :=
  Formal.Valid.sum fun i _ => (hu i).zsmul _

lemma signed_eval [AddCommGroup V] (l : Fin m → ℤ) (u : Fin m → W p) (f : ZMod p → V) :
    (signedWords l u).eval f = ∑ i, (l i).sign • (u i).eval f := by
  simp only [signedWords,Formal.eval_sum,Formal.eval_zsmul]

lemma Compatible.represent (h : Compatible n e Y U s) (hn : 1 ≤ n) (hs : Usable B s)
    (x y : ZMod p) (ho : s.own x = s.own y) (ht : B.tag x = B.tag y) :
    ∃ l : Fin B.m → ℤ, (∀ i, (l i).natAbs ≤ B.M i) ∧
      (∀ i, (l i:ℝ) = B.B (B.Z x - B.Z y) i) ∧
      IBox e U ((B.D:ℝ) * (s.F x - s.F y) -
        ∑ i, (l i).sign • unaryValue B s i (l i).natAbs) := by
  obtain ⟨l,hl,hlin,he⟩ := B.coeff x y ht
  choose a b ha hb wa wb hw hh using fun i => hs.realized i (hl i)
  let R := B.D • Formal.edge x y
  let A := signedWords l a
  let T := signedWords l b
  have hv : R.eval Y = A.eval Y + T.eval Y := by
    rw [show R.eval Y = B.D • (Y x - Y y) by unfold R; rw [Formal.eval_nsmul,
      Formal.eval_edge],he,signed_eval,signed_eval,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← smul_add,hw,← natCast_zsmul,← mul_smul,Int.sign_mul_natAbs]
  have hpow : 2^(n+n) + 2^(n+n) ≤ (2:ℕ)^(4*n) := by
    rw [← mul_two,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hr : R.length ≤ 2^(n+n) := by
    simpa only [R,Formal.length_nsmul,Formal.length_edge,mul_one] using
      B.bound.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right n n))
  have hu := h (R-A) T (((Formal.valid_edge ho).nsmul _).sub (signed_valid l ha))
    (signed_valid l hb) ((Formal.length_sub _ _).trans
      ((Nat.add_le_add hr (signed_length B.size l a wa)).trans hpow))
    ((signed_length B.size l b wb).trans (by omega))
    (by rw [Formal.eval_sub,hv,add_sub_cancel_left])
  change IBox e U ((B.D • Formal.edge x y - signedWords l a).eval s.F +
    (signedWords l b).eval s.J) at hu
  rw [Formal.eval_sub,Formal.eval_nsmul,Formal.eval_edge,nsmul_eq_mul,signed_eval,signed_eval] at hu
  refine ⟨l,hl,hlin,?_⟩
  simp only [hh,smul_sub,sum_sub_distrib]
  rw [sub_sub_eq_add_sub,add_sub_right_comm]
  exact hu

#print axioms Compatible.represent
end PairProof
end Cyclic.Orders.NearFour
end
