import OrdersMetricWordUnary

/-! One signed evaluation per axis suffices,
including axes whose permitted integer coefficients are
arbitrarily large. -/
noncomputable section
namespace Cyclic.Orders.Joint.MetricWord
open Finset Sharp
open Cube (pr pr_mono)
open NearFour (Formal AxisFamily WordSplit Vec)
open NearFour.PairProof (Tag W Tags other signedWords signed_eval signed_valid signed_length)
open ScaledPair (NearBox)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n l j r s m d p b t e k A C L : ℕ}
variable {G : Type} [AddCommGroup G]

section
variable [NeZero p] {Y : ZMod p → Vec r} {U : Control G} {s : Slot p j G} {B : AxisFamily n Y}

lemma Compatible.represent (h : Compatible n e Y U s) (hn : 1 ≤ n) (hs : Usable B s)
    (x y : ZMod p) (ho : s.own x = s.own y) (ht : B.tag x = B.tag y) :
    ∃ l : Fin B.m → ℤ, (∀ i, (l i).natAbs ≤ B.M i) ∧
      (∀ i, (l i:ℝ) = B.B (B.Z x - B.Z y) i) ∧
      Small e U (B.D • (s.F x - s.F y) -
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
  change Small e U ((B.D • Formal.edge x y - signedWords l a).eval s.F +
    (signedWords l b).eval s.J) at hu
  rw [Formal.eval_sub,Formal.eval_nsmul,Formal.eval_edge,signed_eval,signed_eval] at hu
  refine ⟨l,hl,hlin,?_⟩
  simp only [hh,smul_sub,sum_sub_distrib]
  rw [sub_sub_eq_add_sub,add_sub_right_comm]
  simpa only [smul_sub] using hu

#print axioms Compatible.represent
end

/-! Compare the simultaneous split with the fixed
unary choices. The same arbitrary reference word appears
in the three roles, allowing the shifted terms to cancel. -/
section
variable [NeZero p] {Y : ZMod p → Vec r} {U : Control G} {B : AxisFamily n Y}
  {s t' u : Slot p j G} {N : ZMod p → G}

def BaseTest (n e : ℕ) (Y : ZMod p → Vec r) (U : Control G)
    (s t u : Slot p j G) (N : ZMod p → G) :=
  ∀ a b c w : W p, a.Valid s.own → b.Valid t.own → c.Valid u.own →
    a.length ≤ 2^(4*n) → b.length ≤ 2^(4*n) → c.length ≤ 2^(4*n) → w.length ≤ 2^(4*n) →
    a.eval Y = w.eval Y → b.eval Y = w.eval Y → c.eval Y = w.eval Y →
    Small e U (a.eval s.F + b.eval t.F + c.eval u.F - w.eval N)

def sideValue (a b : W p) (s t u : Slot p j G) (N : ZMod p → G) :=
  a.eval s.F - (b.eval t.F + b.eval u.F - b.eval N)

structure Side (e : ℕ) (B : AxisFamily n Y) (U : Control G)
    (s t u : Slot p j G) (N : ZMod p → G) : Prop where
  check : Compatible n e Y U s
  split : ∀ i k, k ≤ B.M i → ∃ a b : W p,
    a.Valid s.own ∧ b.Valid s.other ∧ b.Valid t.own ∧ b.Valid u.own ∧
    a.length ≤ 2^n ∧ b.length ≤ 2^n ∧ a.eval Y + b.eval Y = k • B.v i ∧
    Small (e+1) U (b.eval t.F + b.eval u.F - b.eval N - b.eval s.J)

lemma Side.usable (h : Side e B U s t' u N) : Usable B s := by
  intro i k hk
  obtain ⟨a,b,ha,hb,_,_,h₁,h₂,he,_⟩ := h.split i k hk
  exact ⟨a,b,ha,hb,h₁,h₂,he⟩

lemma Side.live (h : Side e B U s t' u N) (hn : 1 ≤ n) (i : Fin B.m) (k : ℕ) (hk : k ≤ B.M i) :
    ∃ a b : W p, a.Valid s.own ∧ b.Valid t'.own ∧ b.Valid u.own ∧ a.length ≤ 2^n ∧
      b.length ≤ 2^n ∧ a.eval Y + b.eval Y = k • B.v i ∧
      Small (e+2) U (unaryValue B s i k - sideValue a b s t' u N) := by
  obtain ⟨a,b,ha,hb,ht,hu,h₁,h₂,he,hj⟩ := h.split i k hk
  refine ⟨a,b,ha,ht,hu,h₁,h₂,he,?_⟩
  have h0 := h.check.unique hn (h.usable.realized i hk)
    (show Realized n Y s (k • B.v i) (a.eval s.F - b.eval s.J) from ⟨a,b,ha,hb,h₁,h₂,he,rfl⟩)
  convert box_add (h0.mono (Nat.le_succ _)) hj using 1
  unfold sideValue
  abel

def reference (n : ℕ) (Y : ZMod p → Vec r) (v : Vec r) : W p :=
  if h : ∃ w : W p, w.length ≤ 2^n+2^n ∧ w.eval Y = v then Classical.choose h else 0

lemma reference_spec {v : Vec r} {a b : W p}
    (ha : a.length ≤ 2^n) (hb : b.length ≤ 2^n) (he : a.eval Y + b.eval Y = v) :
    (reference n Y v).length ≤ 2^n+2^n ∧ (reference n Y v).eval Y = v := by
  have h : ∃ w : W p, w.length ≤ 2^n+2^n ∧ w.eval Y = v :=
    ⟨a+b,(Formal.length_add _ _).trans (Nat.add_le_add ha hb),(Formal.eval_add _ _ _).trans he⟩
  rw [reference,dif_pos h]
  exact Classical.choose_spec h

lemma width5 (hn : 1 ≤ n) : 2^n+2^n+2^n+2^n+2^n ≤ (2:ℕ)^(4*n) := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show n+3 ≤ 4*n by omega)
  rw [pow_add] at h
  omega

lemma joint (h : BaseTest n e Y U s t' u N) (hn : 1 ≤ n)
    (hs : Side e B U s t' u N) (ht : Side e B U t' u s N) (hu : Side e B U u s t' N)
    (i : Fin B.m) (k : ℕ) (hk : k ≤ B.M i) :
    Small (e+5) U (unaryValue B s i k + unaryValue B t' i k + unaryValue B u i k -
      (reference n Y (k • B.v i)).eval N) := by
  obtain ⟨a,x,ha,hxt,hxu,wa,wx,ea,ia⟩ := hs.live hn i k hk
  obtain ⟨b,y,hb,hyu,hys,wb,wy,eb,ib⟩ := ht.live hn i k hk
  obtain ⟨c,z,hc,hzs,hzt,wc,wz,ec,ic⟩ := hu.live hn i k hk
  obtain ⟨ww,ew⟩ := reference_spec wa wx ea
  have hw := width5 hn
  have hlen (r x y : W p) (hr : r.length ≤ 2^n) (hx : x.length ≤ 2^n) (hy : y.length ≤ 2^n) :
      (r - (x+y)).length ≤ 2^(4*n) :=
    (Formal.length_sub _ _).trans (by have := Formal.length_add x y; omega)
  have hw' := (Formal.length_sub (reference n Y (k • B.v i)) (x+y+z)).trans
    (show (reference n Y (k • B.v i)).length + (x+y+z).length ≤ 2^(4*n) by
      have := Formal.length_add x y
      have := Formal.length_add (x+y) z
      omega)
  have hw0 : (reference n Y (k • B.v i) - (x+y+z)).eval Y =
      k • B.v i - (x.eval Y + y.eval Y + z.eval Y) := by
    rw [Formal.eval_sub,Formal.eval_add,Formal.eval_add,ew]
  have h0 := h _ _ _ _ (ha.sub (hys.add hzs)) (hb.sub (hzt.add hxt))
    (hc.sub (hxu.add hyu)) (hlen a y z wa wy wz) (hlen b z x wb wz wx) (hlen c x y wc wx wy)
    hw' (by rw [hw0,Formal.eval_sub,Formal.eval_add,← ea]; abel)
    (by rw [hw0,Formal.eval_sub,Formal.eval_add,← eb]; abel)
    (by rw [hw0,Formal.eval_sub,Formal.eval_add,← ec]; abel)
  have h1 := box_add ia ib
  have h2 := box_add (ic.mono (Nat.le_succ _)) (h0.mono (by omega : e ≤ e+3))
  have h3 := box_add (h1.mono (Nat.le_succ _)) h2
  simp only [Formal.eval_sub,Formal.eval_add,sideValue] at h3
  convert h3 using 1
  abel

#print axioms joint
end

end Cyclic.Orders.Joint.MetricWord
end
