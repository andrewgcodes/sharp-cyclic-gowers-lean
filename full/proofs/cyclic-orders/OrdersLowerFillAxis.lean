import OrdersLowerFillTree

/-! Exact and approximate identities for the one-dimensional tree.
The smallness estimate uses the number of different joins, irrespective
of how many identical subtrees the full binary tree would have. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Primitive
set_option autoImplicit false
variable {V : Type} [AddCommGroup V] {B : Balls V} {D N : ℕ}
  {C : Pair ℤ V}

def err (C : Pair ℤ V) := delta (fun x => tree x C) - C

lemma err_even (n : ℕ) : err C (n+n) 1 = C 0 0 - C 0 1 := by
  have h1 : tree (1:ℤ) C = -C 0 0 + C 0 1 := by
    have h := natTree_odd 0 C
    simpa [tree] using h
  simp only [err,Pi.sub_apply,delta,h1,← Nat.cast_add,← Nat.cast_succ,
    tree_nat,natTree_odd]
  push_cast
  abel

lemma err_diag (n : ℕ) : err C n n = 0 := by
  simp only [err,Pi.sub_apply,delta,← Nat.cast_add,tree_nat,natTree_even]
  abel

lemma err_inv (n : ℕ) : err C (n:ℤ) (-n) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simpa using err_diag (C := C) 0
  simp only [err,Pi.sub_apply,delta,add_neg_cancel,tree_zero,tree_nat]
  rw [tree,if_pos (by omega)]
  simp only [Int.natAbs_neg,Int.natAbs_natCast,AddMonoidHom.sub_apply,
    AddMonoidHom.neg_apply,valAt_apply,neg_neg]
  abel

lemma tree_binary (hs : Sym C)
    (hc : Assoc B D (InRange (4 * 2^N)) C) :
    Binary B D (2^N) (err C) := by
  have hm : (1:ℤ) ≤ 2^N := one_le_pow₀ (by decide)
  have h0 : InRange (4 * (2:ℤ)^N) 0 := by unfold InRange; omega
  refine ⟨hm,hs.residual _,hc.residual _,?_,?_,?_,?_⟩
  · intro x hx
    refine change_near (hc.zero h0 hx) ?_
    simp only [err,delta,Pi.sub_apply,add_zero,tree_zero,hs x 0]
    abel
  · intro x hx
    rw [← Int.toNat_of_nonneg hx]
    exact err_diag _
  · intro x hx
    rw [← Int.toNat_of_nonneg hx,err_even]
    exact hc.zero h0 (by unfold InRange; omega)
  · intro x
    rcases le_total 0 x with hx|hx
    · rw [← Int.toNat_of_nonneg hx]
      exact err_inv _
    rw [show err C x (-x) = err C (-x) x from hs.residual _ _ _]
    simpa only [Int.toNat_of_nonneg (neg_nonneg.mpr hx),neg_neg] using err_inv (C := C) (-x).toNat

lemma range_iff {M : ℕ} {x : ℤ} : InRange (M:ℤ) x ↔ x.natAbs ≤ M := by
  unfold InRange
  omega

lemma bit_range {x : ℤ} : InRange (2^N) x ↔ x.natAbs ≤ 2^N := by
  simpa using (range_iff (M := 2^N) (x := x))

variable [Module ℚ V] (hB : Short.Lift.Stable B)
include hB

lemma natTree_small (h : ∀ x y, InRange (2^N) x → InRange (2^N) y → B.near D (C x y))
    {s n : ℕ} (hn : n ≤ 2^s) (hn' : n ≤ 2^N) :
    B.near ((2*s+3)*D) (natTree n C) := by
  have hm : (1:ℤ) ≤ 2^N := one_le_pow₀ (by decide)
  have h0 : InRange ((2:ℤ)^N) 0 := by unfold InRange; omega
  have h1 : InRange ((2:ℤ)^N) 1 := by unfold InRange; omega
  have hh := h 0 0 h0 h0
  induction s generalizing n with
  | zero =>
    rcases (show n = 0 ∨ n = 0+0+1 by simp at hn; omega) with rfl|rfl
    · rw [natTree_zero]
      exact B.mono (Nat.le_mul_of_pos_left _ (by decide)) (B.inv hh)
    rw [natTree_odd 0 C]
    simp only [zero_add,natTree_zero,Nat.cast_zero]
    exact B.mono (by omega) (B.triangle (B.inv hh) (h 0 1 h0 h1))
  | succ s ih =>
    let m := n / 2
    rw [pow_succ] at hn
    have hy := ih (n := m) (by unfold m;omega) (by unfold m;omega)
    have hM : InRange (2^N) (m:ℤ) := bit_range.mpr (by simp; unfold m; omega)
    have hx := B.triangle (near_twice hB hy) (h _ _ hM hM)
    rcases (show n = m+m ∨ n = m+m+1 by unfold m;omega) with e|e
    · rw [e,natTree_even]
      exact B.mono (by nlinarith) hx
    have hM' : InRange (2^N) ((m:ℤ)+m) := bit_range.mpr (by omega)
    rw [e,natTree_odd,natTree_even]
    exact B.mono (by nlinarith) (B.triangle hx (h _ _ hM' h1))

lemma tree_small (h : ∀ x y, InRange (2^N) x → InRange (2^N) y → B.near D (C x y))
    {z : ℤ} (hz : z.natAbs ≤ 2^N) :
    B.near ((2*N+5)*D) (tree z C) := by
  have h0 : InRange ((2:ℤ)^N) 0 := bit_range.mpr (by simp)
  rw [tree]
  split
  · have hn := natTree_small hB h hz hz
    have he := h (-z) z (bit_range.mpr (by simpa only [Int.natAbs_neg] using hz)) (bit_range.mpr hz)
    simp only [AddMonoidHom.sub_apply,AddMonoidHom.neg_apply,valAt_apply]
    exact B.mono (by nlinarith) (B.minus (B.minus (B.inv (h 0 0 h0 h0)) hn) he)
  · have ht : z.toNat ≤ 2^N := by omega
    exact B.mono (Nat.mul_le_mul_right _ (by omega)) (natTree_small hB h ht ht)

#print axioms tree_binary
#print axioms tree_small
end Cyclic.Orders.Agreement.Primitive
end
