import OrdersWordQueriesPrepare

/-! One prefix and one suffix on the two sides of
the integer measurement. A defect has an input tag and a joint
suffix tag, plus a pointwise error on the old scalar list. -/
noncomputable section
namespace Cyclic.Orders.Joint.Mixed
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open Denom.Exact (IBox)
open Cyclic.Orders.NearFour
open Cyclic.Orders.NearFour.Anchor (realZ)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {n p j r m d b l e k : ℕ} [NeZero p]

open Ordered (D Row)
open Stencil (boxes)
open Menu (eval)
variable {Y : ZMod p → Vec r} {W : Vec d} {U : Vec m}
open Walks (Palette)
open Digits (Tuple)
open Tests (Ask TrueAt Value)
open NearFour (Formal)
variable {n₀ s t : ℕ} {I : Type} [Fintype I] [AddCommGroup I]

section
structure Leaf (n e : ℕ) (W : Vec d) (F : ZMod p → ZMod p → ℝ) where
  r : ℕ
  z : ZMod p → Fin r → ℤ
  C : ZMod p → Vec r
  tuple : Tuple n z
  row : Palette n (boxes r e W) C
  formula : ∀ x y, F x y = eval (C y) (z x)

structure Family (n e : ℕ) (W : Vec d) (f : I → ZMod p → ZMod p → ℝ) where
  row : ∀ a, Leaf n e W (f a)
  P : Idx n → ZMod p → ZMod p → ℝ
  reg : ∀ i, Leaf n e W (P i)
  key : I → I → Idx n
  left : I → I → ZMod p → Idx n
  right : I → I → ZMod p → Idx n
  X : I → I → Idx n → ZMod p → ℝ
  Y : I → I → ZMod p → Idx n → ℝ
  defect : ∀ a b x y, IBox (n+e) W
    (f a x y + f b x y - f (a+b) x y - P (key a b) x y -
      X a b (left a b x) y - Y a b x (right a b y))

structure Private (n s : ℕ) (W : Vec d) (f : I → ZMod p → ZMod p → ℝ) where
  S : I → Prop
  mass : eps s ≤ pr S
  q : ℕ
  pos : 1 ≤ q
  bound : q ≤ 2^s
  V : I → Vec (s*n)
  tag : I → ZMod p → Idx s
  hit : ∀ a, S a → ∀ x y z, tag a y = tag a z →
    Wide.Pair (V a) W (2*n+(s+1)) (2*n+(s+1)) (q • (f a x y - f a x z))
end

/-! Pairing the coefficient difference with a word of
bounded digits uses the same private progression at every input. -/
section
lemma value {q : ℕ} {c : ZMod p → Vec r} {w : ZMod p → Fin r → ℤ} (hw : Tuple n w)
    {P : Vec m} {T : Idx s → Vec r} {u : ZMod p → Idx s}
    (h : ∀ x i, Wide.Pair P W s s ((q • c x - T (u x)) i))
    (x y z : ZMod p) (he : u y = u z) :
    Wide.Pair P W (2*n+(s+1)) (2*n+(s+1))
      (q • (eval (c y) (w x) - eval (c z) (w x))) := by
  have hv (i) : Wide.Pair P W (s+1) (s+1) (q • (c y i - c z i)) := by
    have h₁ := Tests.pair_sub (h y i) (h z i)
    simpa only [he,Pi.sub_apply,Pi.smul_apply,sub_sub_sub_cancel_right,smul_sub] using h₁
  have hh := Wide.evaluate hv (Digits.length hw.1 (hw.2.1 x))
  let L : ℝ →+ ℝ := AddMonoidHom.mk' (fun a => q • a) (fun a b => smul_add _ a b)
  change Wide.Pair P W _ _ (L (eval (c y) (w x) - eval (c z) (w x)))
  rw [← Menu.eval_sub,← Menu.eval_map]
  exact hh

#print axioms value
end

/-! Read each suffix vector with one multiplier,
padding to a common rank. Freeze the multiplier before the two
intersection tests. -/
section
theorem private_rows :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {p n e d : ℕ} [NeZero p], 2 ≤ n → e ≤ n →
      p ≤ 2^(n^2+1) → n*d ≤ 2^(48*n) →
      ∀ {I : Type} [Fintype I] [AddCommGroup I] {W : Vec d} {f : I → ZMod p → ZMod p → ℝ},
      (∀ a, Leaf n e W (f a)) → Nonempty (Private n (L*n) W f) := by
  obtain ⟨L,hL,h⟩ := Relay.vector
  refine ⟨L,hL,?_⟩
  intro p n e d _ hn he hp hd I _ _ W f F
  choose q T u P hq hb hv using fun a => (h hn he hp
    ((Nat.mul_le_mul_right d (F a).tuple.1).trans hd) (F a).row).2
  choose V hV using fun a =>
    NearFour.Three.box_pad (Nat.mul_le_mul_left (L*n) (F a).tuple.1) (P a)
  let key (i) : Idx (L*n) := ⟨q i-1,by have := hq i; have := hb i; omega⟩
  have h₀ : eps 0 ≤ pr (fun _ : I => True) := by rw [Cube.pr_true];simp [eps]
  obtain ⟨c,hc⟩ := Return.pigeon _ key h₀
  rw [zero_add] at hc
  refine ⟨⟨_,hc,c.val+1,by omega,c.isLt,V,u,?_⟩⟩
  intro a ha x y z htag
  have hq' : q a-1 = c.val := congrArg Fin.val ha.2
  rw [show c.val+1=q a by have := hq a;omega,(F a).formula,(F a).formula]
  obtain ⟨b,w,hb,hw,hh⟩ := value (F a).tuple (hv a) x y z htag
  exact ⟨b,w,hV a _ _ hb,hw,hh⟩

#print axioms private_rows
end

end Cyclic.Orders.Joint.Mixed
end
