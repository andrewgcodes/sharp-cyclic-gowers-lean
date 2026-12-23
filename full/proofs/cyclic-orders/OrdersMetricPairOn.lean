import OrdersMetricPairPoint

/-! The visible lifts, the hidden vector, the congruences,
and the lifted error all refer to the very same original
triple restriction. -/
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
open NearFour.Metric (Close)
open NearFour (Lifts)
variable {V K : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup K]
    {Y : ZMod p → Vec s} [NeZero p] {B : AxisFamily n Y} {F : ZMod p → ZMod p → G}
    {U : Control G} {T : ZMod p → Prop} {f : G →+ K} {ρ : Vec r × Vec d →+ K}
    {cover : V →+ K} {R : ℝ} {q u : ℕ}
open ScaledPair (Pair)
open Response (Point)
open Response.Refine (Chosen)
open NearFour.PairProof (front back front_append back_append join_lifts)
variable {π : Vec r →+ G} {g : V →+ G} {Q H : ℝ} {M D : ℕ}
open Response.TripleSlope (companion)
open ScaledPair (Extension unrow)
variable {v h a c : ℕ} {E : Point (ZMod p) → Prop} {i : Fin 3} {f₀ : ZMod p → ZMod p → G}

section
structure OnTriples (π : Vec r →+ G) (g : V →+ G) (E : Point (ZMod p) → Prop)
    (i : Fin 3) (f₀ : ZMod p → ZMod p → G) (n d : ℕ) where
  S : Point (ZMod p) → Prop
  sub : ∀ t, S t → E t
  pop : eps n ≤ pr S
  a : ℕ
  b : ℕ
  X : ZMod p → Vec a
  Y : ZMod p → Vec b
  hx : Lifts n X
  hy : Lifts n Y
  D : ℕ
  lo : 1 ≤ D
  hi : D ≤ 2^n
  P : BiForm (V × Vec d) a b
  W : Vec d →ₗ[ℝ] V
  ok : ∀ t, S t →
    let z := companion i t
    Matches π g W (2^n) (P.eval (X z.1) (Y z.2)) (D • f₀ z.1 z.2)

lemma OnTriples.mono (A : OnTriples π g E i f₀ n d) (hn : n ≤ m) :
    Nonempty (OnTriples π g E i f₀ m d) := by
  refine ⟨⟨A.S,A.sub,(eps_le hn).trans A.pop,A.a,A.b,A.X,A.Y,
    A.hx.mono hn,A.hy.mono hn,A.D,A.lo,A.hi.trans (Nat.pow_le_pow_right (by decide) hn),
    A.P,A.W,fun t ht => ?_⟩⟩
  exact (A.ok t ht).mono (pow_le_pow_right₀ (by norm_num) hn)

#print axioms OnTriples.mono
end

/-! Pull back both visible coordinate lists and their
joint formula onto a positive-density subset of the original
triple domain. -/
section
theorem on_set
    (A : Extension π v h m E i f₀)
    {X : Surface j e B (fun x => q • unrow A.g x) U T}
    (W : Matched π g X b d)
    (y : ZMod p) (Z : ZMod p → Vec a) (hz : Lifts c Z) (C : V) (L : Vec a →ₗ[ℝ] V)
    (hl : 1 ≤ M) (hq : 1 ≤ q)
    {J : Pair p → Prop} (hJ : eps l ≤ pr J)
    (he : ∀ x z, J (x,z) → W.S x ∧ A.S (x,z) ∧ A.S (x,y) ∧
      (X.s x).own z = (X.s x).own y ∧ B.tag z = B.tag y ∧
      Close π (2^(m+c)) (M • f₀ x y - g (C+L (Z x))))
    (hs : l+v ≤ k) (hm : b+c ≤ k) (hn : n ≤ k)
    (hd : M*(W.D*B.D*q) ≤ 2^k)
    (hr : M*radius r d B.m e b + ↑(W.D*B.D*q)*(2:ℝ)^(m+c) ≤ 2^k) :
    Nonempty (OnTriples π g E i f₀ k d) := by
  obtain ⟨E',h₀,h₁,h₂⟩ := A.keep (Z:=J) (fun z h => (he _ _ h).2.1) hJ
  let D := W.D*B.D*q
  refine ⟨⟨E',h₀,(eps_le hs).trans h₁,_,_,
    fun x => Fin.append (W.Z x) (Z x),B.Z,(join_lifts W.lift hz).mono hm,B.lift.mono hn,
    M*D,Nat.mul_pos hl (Nat.mul_pos (Nat.mul_pos W.lo B.dpos) hq),hd,
    writePair B W.c W.L y C L M D,W.W,?_⟩⟩
  intro t ht
  obtain ⟨hj,hu⟩ := h₂ t ht
  obtain ⟨hw,_,ha,ho,hb,hc⟩ := he _ _ hj
  exact (W.point _ hw y _ ho hb (g₀:=f₀) hu (A.same _ ha).2 C L Z hc (by positivity)).mono hr

#print axioms on_set
end

end Cyclic.Orders.Joint.MetricWord
end
