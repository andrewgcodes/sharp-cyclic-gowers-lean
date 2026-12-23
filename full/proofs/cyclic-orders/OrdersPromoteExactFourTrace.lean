import OrdersPromoteExactFourBlocks
import OrdersPromoteExactFourCount

/-! A trace stores a cover at every remaining length. This is the
reverse passage through the enlargements, expressed as an invariant.
The first budget counts bits of error dilation and the second charges
the logarithm of the number of translates. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Halve
open Finset
open scoped Classical Pointwise
set_option autoImplicit false
variable {G I : Type} [AddCommGroup G] {Z V W : Set G}
  {R a b c d e f g l J q : ℕ}

def Trace (R e c : ℕ) (Z V : Set G) : Prop :=
  ∀ N : ℕ, N * 2^e ≤ 2^R → HalvingCover (sums N Z) (sums (N*2^e) V) c

lemma Trace.start (V : Set G) (R : ℕ) : Trace R 0 0 V V :=
  fun _ _ => HalvingCover.single (by simp)

lemma Trace.compose (h : Trace R e c Z V) (h' : Trace R f d W Z) :
    Trace R (e+f) (c+d) W V := by
  intro N hn
  rw [add_comm e,pow_add,← Nat.mul_assoc] at hn ⊢
  rw [Nat.add_comm c]
  have hn' : N*2^f ≤ 2^R := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hn
  exact (h' N hn').trans (h _ hn)

lemma Trace.dilate (h : Trace R e c Z V) (d : ℕ) :
    Trace R (e+d) c (sums (2^d) Z) V := by
  have h₁ : Trace R d 0 (sums (2^d) Z) Z :=
    fun N _ => HalvingCover.single (by rw [sums_mul])
  exact h.compose h₁

lemma symm_sum (T : Finset I) (A : I → Set G) (h : ∀ i ∈ T, SymmZero (A i)) :
    SymmZero (∑ i ∈ T, A i) := by
  induction T using Finset.induction_on with
  | empty => simp [SymmZero]
  | @insert i T hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).pair (ih fun j hj => h j (mem_insert_of_mem hj))

lemma member_sum (T : Finset I) (A : I → Set G) (x : I → G) (h : ∀ i ∈ T, x i ∈ A i) :
    (∑ i ∈ T, x i) ∈ ∑ i ∈ T, A i := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact Set.add_mem_add (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

lemma cover_sum (T : Finset I) (A : I → Set G) {n : ℕ}
    (h : ∀ i ∈ T, HalvingCover (A i) (sums n Z) J) :
    HalvingCover (∑ i ∈ T, A i) (sums (T.card*n) Z) (T.card*J) := by
  induction T using Finset.induction_on with
  | empty => apply HalvingCover.single; simp
  | @insert i T hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,add_mul,one_mul,add_mul,one_mul,
      Nat.add_comm (T.card*n),Nat.add_comm (T.card*J),sums_add]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

def pool (l b : ℕ) (Z : Set G) (T : Finset I) (A : I → Set G) : Set G :=
  sums (2*l*b) Z + ∑ i ∈ T, sums b (A i)

lemma pool_symm (hz : SymmZero Z) (T : Finset I) (A : I → Set G)
    (ha : ∀ i ∈ T, SymmZero (A i)) : SymmZero (pool l b Z T A) :=
  (hz.iter _).pair (symm_sum T _ fun i hi => (ha i hi).iter _)

lemma pool_contains (hz : SymmZero Z) (hl : 1 ≤ l) (hb : 1 ≤ b)
    (T : Finset I) (A : I → Set G) (ha : ∀ i ∈ T, SymmZero (A i)) :
    Z ⊆ pool l b Z T A := by
  intro x hx
  have ht := (symm_sum T _ fun i hi => (ha i hi).iter b).1
  exact (add_zero x) ▸ Set.add_mem_add (sums_single hz.1 (Nat.mul_pos (Nat.mul_pos (by decide) hl) hb : 1 ≤ 2*l*b) hx) ht

lemma pool_cost (hz : SymmZero Z) (T : Finset I) (A : I → Set G)
    (ha : ∀ i ∈ T, SymmZero (A i)) (ht : T.card ≤ l)
    (hc : ∀ i ∈ T, HalvingCover (sums a (A i)) Z J)
    (hb : J+1 ≤ a) (hq : (2^q-1)*J ≤ a) (hR : R < q*d)
    (he : 4*(2*l*b + l*(d*(2*q+1)*b)) ≤ 2^e)
    (hl : 1 ≤ l) :
    Trace R e (l*(d*J)) (sums 4 (pool l b Z T A)) Z := by
  intro N hn
  have he' : 4*b ≤ 2^e := by
    apply le_trans _ he
    apply Nat.mul_le_mul_left
    exact le_trans (Nat.le_mul_of_pos_left _ (by positivity)) (Nat.le_add_right _ _)
  have hm : (N*4)*b < (2^q)^d := by
    rw [Nat.mul_assoc,← pow_mul]
    exact lt_of_le_of_lt ((Nat.mul_le_mul_left N he').trans hn)
      (Nat.pow_lt_pow_right (by decide) hR)
  have hh (i) (hi : i ∈ T) := extrapolate (ha i hi) hz (hc i hi) hb hq hm
  have hd := cover_sum T _ hh
  have hf : HalvingCover (sums ((N*4)*(2*l*b)) Z) (sums ((N*4)*(2*l*b)) Z) 0 :=
    HalvingCover.single Set.Subset.rfl
  have h := hf.add hd
  rw [zero_add,← sums_add] at h
  rw [← sums_mul,pool,sums_pair,← sums_mul]
  have hsum : sums (N*4) (∑ i ∈ T, sums b (A i)) = ∑ i ∈ T, sums ((N*4)*b) (A i) := by
    let m := N*4
    suffices ∀ U : Finset I, sums m (∑ i ∈ U, sums b (A i)) = ∑ i ∈ U, sums (m*b) (A i) from this T
    intro U
    induction U using Finset.induction_on with
    | empty => rw [sum_empty,sum_empty]; exact nsmul_zero m
    | @insert i U hi ih => rw [sum_insert hi,sum_insert hi,sums_pair,ih,← sums_mul]
  rw [hsum]
  apply h.mono Set.Subset.rfl _ (Nat.mul_le_mul_right _ ht)
  apply sums_order hz.1
  calc
    _ ≤ N*4*(2*l*b) + l*(d*(2*q+1)*(N*4*b)) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _
    _ = N*(4*(2*l*b + l*(d*(2*q+1)*b))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left N he

#print axioms Trace.compose
#print axioms pool_cost
end Cyclic.Orders.NearFour.Exact.Halve
end
