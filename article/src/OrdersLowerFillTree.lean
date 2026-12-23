import OrdersLowerFillSigned

/-! Binary trees for one coordinate. The leaf convention at zero is
chosen so the primitive of any actual coboundary is exact modulo its
linear values on the positive basis vectors. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Primitive
set_option autoImplicit false
variable {V H : Type} [AddCommGroup V]
  {B : Balls V} {D N : ℕ}

def valAt (x y : H) : Pair H V →+ V := AddMonoidHom.mk' (fun C => C x y) (by intros; rfl)

@[simp] lemma valAt_apply (x y : H) (C : Pair H V) : valAt x y C = C x y := rfl

def natTree (n : ℕ) : Pair ℤ V →+ V :=
  if hn : n = 0 then -valAt 0 0
  else
    let m := n / 2
    let l := natTree m
    l + l + valAt (m:ℤ) m + if n % 2 = 0 then 0 else valAt ((m:ℤ) + m) 1
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)

def tree (z : ℤ) : Pair ℤ V →+ V :=
  if z < 0 then -valAt 0 0 - natTree z.natAbs - valAt (-z) z else natTree z.toNat

@[simp] lemma tree_nat (n : ℕ) (C : Pair ℤ V) : tree n C = natTree n C := by
  simp only [tree,not_lt.mpr (Int.natCast_nonneg _),if_false,Int.toNat_natCast]

@[simp] lemma natTree_zero (C : Pair ℤ V) : natTree 0 C = -C 0 0 := by
  rw [natTree]; simp

@[simp] lemma tree_zero (C : Pair ℤ V) : tree 0 C = -C 0 0 := by simp [tree]

lemma natTree_even (n : ℕ) (C : Pair ℤ V) :
    natTree (n+n) C = natTree n C + natTree n C + C n n := by
  by_cases h : n = 0
  · subst n; simp
  rw [natTree,dif_neg (by omega)]
  simp only [show (n+n)/2=n by omega,show (n+n)%2=0 by omega,if_true,add_zero,
    AddMonoidHom.add_apply,valAt_apply]

lemma natTree_odd (n : ℕ) (C : Pair ℤ V) :
    natTree (n+n+1) C = natTree (n+n) C + C (n+n) 1 := by
  rw [natTree,dif_neg (by omega)]
  simp only [show (n+n+1)/2=n by omega,if_neg (show (n+n+1)%2≠0 by omega),
    natTree_even,AddMonoidHom.add_apply,valAt_apply]

lemma natTree_delta (n : ℕ) (f : ℤ → V) :
    natTree n (delta f) = f n - (n:ℤ) • f 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n; simp [delta]
    let m := n/2
    have hm : m < n := by unfold m; omega
    have he : natTree (m+m) (delta f) = f (↑m+↑m) - ((m:ℤ)+m) • f 1 := by
      rw [natTree_even,ih _ hm,delta,add_smul]
      abel
    rcases (show n=m+m ∨ n=m+m+1 by unfold m; omega) with h|h
    · rw [h,he,Nat.cast_add]
    rw [h,natTree_odd,he,delta,Nat.cast_add,Nat.cast_one,Nat.cast_add]
    simp only [add_smul,one_smul]
    abel

lemma tree_delta (z : ℤ) (f : ℤ → V) : tree z (delta f) = f z - z • f 1 := by
  rw [tree]
  by_cases h : z < 0
  · simp only [if_pos h,AddMonoidHom.sub_apply,AddMonoidHom.neg_apply,valAt_apply,
      natTree_delta,show (z.natAbs:ℤ) = -z by omega,neg_smul,delta,neg_add_cancel]
    abel
  rw [if_neg h,natTree_delta,Int.toNat_of_nonneg (by omega)]

#print axioms tree_delta
end Cyclic.Orders.Agreement.Primitive
end
