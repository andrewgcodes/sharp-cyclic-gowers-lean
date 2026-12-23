import OrdersScaledFirstRun

/-! Combine the uniform multiplier, bounded tag,
actual lifted clock and whole-intersection estimate on a single
retained row set. -/
noncomputable section
namespace Cyclic.Orders.Joint.ScaledPair
open Finset Denom.Exact
open Ordered (Idx Row PrefixOK PrefixErr slice)
open NearFour (Vec Formal Lifts)
open NearFour.Metric (Close)
open Walks (Palette)
open Cube (pr pr_mono)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {G Z : Type} [AddCommGroup G] [AddCommGroup Z] [Module ℝ Z]
    {n m p r d k l s b a c j : ℕ}
    {π : Vec r →+ G} {cover : Z →+ G}
    {F : ZMod p → ZMod p → G}
open NearFour (StableGrid)
variable {E : Table π n m F} {D q L N B : ℕ}

section
variable [Fact (Nat.Prime p)] {S : ZMod p → Prop} {i : ℕ}

structure Selection (π : Vec r →+ G) (F : ZMod p → ZMod p → G)
    (S : ZMod p → Prop) (q h h' l a c N B : ℕ) where
  T : ZMod p → Prop
  uses : ∀ x, T x → S x
  mass : eps h ≤ pr T
  d : ℕ
  Y : ZMod p → Vec d
  lifts : Lifts c Y
  stable : StableGrid c Y
  clock : ∀ w : Formal (ZMod p), w.eval Y = 0 → w.eval id = 0
  u : ℕ
  U : Fin u → G
  rank : u ≤ B
  D : ℕ
  lo : 1 ≤ D
  hi : D ≤ 2^a
  mult : q ∣ D
  colors : ZMod p → ZMod p → Idx h'
  test : ∀ x, T x → ∀ w : Formal (ZMod p), w.length ≤ 2^l →
    w.Valid (colors x) → w.eval Y = 0 → NearBox π (2^N) U N (D • w.eval (F x))

theorem select (R : Charts π cover E j k)
    (hq : 1 ≤ q) (hq' : q ≤ 2^j) (hs : ∀ x, S x → (R.live x).q = q)
    (hk : m+n ≤ k) (hj : j ≤ k) (hL : budget b j+l+k+4 ≤ L)
    (Q : Initial π b L N a s (fun _ : Fin 0 => 0) (columns R) E.key S)
    (hQ : Q.u ≤ B) (Y : ZMod p → Vec i) (hY : Lifts c Y) (hy : StableGrid c Y)
    (hkill : ∀ w : Formal (ZMod p), w.eval Y = 0 →
      w.eval id = 0 ∧ ∀ i, w.eval (fixed R Q.a Q.c i) = 0) :
    Nonempty (Selection π F S q (Tests.density b n s) (b*(j+(j+(j+n)))) l (a+budget b j) c N B) := by
  obtain ⟨D,hD,hD',hqD,hfixed⟩ := denominator hq hq' (fun i => (R.live (Q.a i)).q)
    (fun i => (R.proto (Q.c i)).q) (fun i => (R.live _).lo) (fun i => (R.live _).hi)
    (fun i => (R.proto _).lo) (fun i => (R.proto _).hi)
  let σ := Fintype.equivFinOfCardEq (tag_card (b:=b) (j:=j) (n:=n))
  refine ⟨⟨Q.T,Q.valid,Q.pop,_,Y,hY,hy,fun w hw => (hkill w hw).1,_,Q.U,hQ,
    Q.D*D,Nat.mul_pos Q.lo hD,?_,dvd_mul_of_dvd_right hqD _,
    fun x => σ ∘ tag R Q.a Q.c x,?_⟩⟩
  · rw [pow_add]
    exact Nat.mul_le_mul Q.hi hD'
  intro x hx w hw ht he
  exact run_test R Q hs hk hj hL hqD hD' hfixed hx hw
    (ht.mono (fun _ _ e => σ.injective e)) (hkill w he).1 (hkill w he).2

#print axioms select
end

/-! Choose the lift and tag budgets before the word
length. The first common box uses at most a constant times
the input scale times the rank enlargement. -/
section
theorem first_uniform (b A : ℕ) (hb : 1 ≤ b) (ha : 1 ≤ A) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, ∃ K N : ℕ, 1 ≤ K ∧
    ∀ {n t : ℕ}, N ≤ n → 2 ≤ t → t ≤ n → n ≤ t^b → ∃ H : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], H ≤ p →
    ∀ {G Z : Type} [AddCommGroup G] [AddCommGroup Z] [Module ℝ Z]
      {r m j k l : ℕ}, r ≤ 2^(A*n) → m+n ≤ k → j ≤ k → k ≤ A*n → l ≤ L*n →
    ∀ {π : Vec r →+ G} {cover : Z →+ G} {F : ZMod p → ZMod p → G}
      {E : Table π n m F} (R : Charts π cover E j k) {S : ZMod p → Prop} {s q : ℕ},
      eps s ≤ pr S → 1 ≤ q → q ≤ 2^j → (∀ x, S x → (R.live x).q = q) →
    let u := 1+8*b
    Nonempty (Selection π F S q (Tests.density u n s) (u*(j+(j+(j+n)))) l
      (n+budget u j) (C*n) (K*n) (K*(1+0+j*t))) := by
  let u := 1+8*b
  let V := A+(u+u)*A
  obtain ⟨C,hC,h⟩ := clock V (by unfold V;omega)
  refine ⟨C,hC,fun L => ?_⟩
  let D := budget u A + L + A + 4
  obtain ⟨K,N,hK,hf⟩ := family b D hb
  refine ⟨K,N,hK,?_⟩
  intro n t hN ht ht' hn
  have hn' : 2 ≤ n := ht.trans ht'
  obtain ⟨H,hH⟩ := h n hn'
  refine ⟨H,?_⟩
  intro p _ hp G Z _ _ _ r m j k l hr hk hj hk' hl π cover F E R S s q hs hq hq' hqS
  have hd : A ≤ D := by unfold D;omega
  have hj' := hj.trans hk'
  have hu : j ≤ D*n^3 := hj'.trans (Nat.mul_le_mul hd (Nat.le_self_pow (by decide) _))
  have hdim : r ≤ 2^(D*n) := hr.trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hd))
  have hy : j ≤ V*n := hj'.trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
  have hy' : (u+u)*j ≤ V*n := (Nat.mul_le_mul_left _ hj').trans (by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right n (Nat.le_add_left ..))
  obtain ⟨Q,hQ⟩ := first E.key S hs (columns R) (fun _ : Fin 0 => 0)
    (by omega : 1 ≤ 1+8*b) (hf hN ht ht' hn hdim hu (Nat.zero_le _) π)
  obtain ⟨i,Y,hY,hg,he⟩ := hH hp hy hy' _ (R.fixed_lift Q.a Q.c)
  have hbudget : budget u j ≤ budget u A * n := by
    unfold budget
    rw [add_mul A (u*(A+A)),mul_assoc u (A+A),add_mul A A]
    exact Nat.add_le_add hj' (Nat.mul_le_mul_left _ (Nat.add_le_add hj' hj'))
  have hL : budget u j+l+k+4 ≤ D*n := by
    unfold D
    rw [add_mul,add_mul,add_mul]
    omega
  exact select R hq hq' hqS hk hj hL Q hQ Y hY hg he

#print axioms first_uniform
end

end Cyclic.Orders.Joint.ScaledPair
end
