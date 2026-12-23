import OrdersReturnNearFourBridgeDefs
import OrdersReturnNearFourPalette
import OrdersRectNearFourBoxes

/-! Unary choices from a single witness per label. The two words
representing an argument can be changed together at bounded cost.
The additivity check uses only three such word pairs, even on long axes. -/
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
open Three (box_neg box_add box_sub)
abbrev Tag (n : ℕ) := Fin (2^n)
abbrev W (p : ℕ) := Formal (ZMod p)

structure Slot (p j : ℕ) where
  own : ZMod p → Tag j
  other : ZMod p → Tag j × Tag j
  F : ZMod p → ℝ
  J : ZMod p → ℝ

variable [NeZero p] {Y : ZMod p → Vec r} {U : Vec d}

def Compatible (n e : ℕ) (Y : ZMod p → Vec r) (U : Vec d) (s : Slot p j) : Prop :=
  ∀ a b : W p, a.Valid s.own → b.Valid s.other → a.length ≤ 2^(4*n) → b.length ≤ 2^(4*n) →
    a.eval Y = b.eval Y → IBox e U (a.eval s.F + b.eval s.J)

def Realized (n : ℕ) (Y : ZMod p → Vec r) (s : Slot p j) (v : Vec r) (h : ℝ) :=
  ∃ a b : W p, a.Valid s.own ∧ b.Valid s.other ∧ a.length ≤ 2^n ∧ b.length ≤ 2^n ∧
    a.eval Y + b.eval Y = v ∧ h = a.eval s.F - b.eval s.J

def Usable (B : AxisFamily n Y) (s : Slot p j) :=
  ∀ i t, t ≤ B.M i → WordSplit n Y s.own s.other (t • B.v i)

def unaryValue (B : AxisFamily n Y) (s : Slot p j) (i : Fin B.m) (t : ℕ) :=
  if t = 0 then (0:ℝ)
  else if h : ∃ h : ℝ, Realized n Y s (t • B.v i) h then Classical.choose h else 0

variable {B : AxisFamily n Y} {s : Slot p j}

lemma unary_zero (B : AxisFamily n Y) (s : Slot p j) (i : Fin B.m) :
    unaryValue B s i 0 = 0 := if_pos rfl

lemma Usable.realized (h : Usable B s) (i : Fin B.m) {t : ℕ} (ht : t ≤ B.M i) :
    Realized n Y s (t • B.v i) (unaryValue B s i t) := by
  by_cases h0 : t = 0
  · subst t
    exact ⟨0,0,Formal.valid_zero _,Formal.valid_zero _,by simp,by simp,by simp,
      by simp [unary_zero]⟩
  have he : ∃ v, Realized n Y s (t • B.v i) v := by
    obtain ⟨a,b,ha,hb,h₁,h₂,he⟩ := h i t ht
    exact ⟨_,a,b,ha,hb,h₁,h₂,he,rfl⟩
  rw [unaryValue,if_neg h0,dif_pos he]
  exact Classical.choose_spec he

lemma width4 (hn : 1 ≤ n) : 2^n + 2^n + 2^n + 2^n ≤ (2:ℕ)^(4*n) := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show n+2 ≤ 4*n by omega)
  rw [pow_add] at h
  omega

lemma Compatible.unique (h : Compatible n e Y U s) (hn : 1 ≤ n)
    {v : Vec r} {x y : ℝ} (hx : Realized n Y s v x) (hy : Realized n Y s v y) :
    IBox e U (x-y) := by
  obtain ⟨a,b,ha,hb,h₁,h₂,hv,rfl⟩ := hx
  obtain ⟨c,d,hc,hd,h₃,h₄,hw,rfl⟩ := hy
  have hlen := width4 hn
  have hh := h (a-c) (d-b) (ha.sub hc) (hd.sub hb)
    ((Formal.length_sub a c).trans (by omega)) ((Formal.length_sub d b).trans (by omega))
    (by rw [Formal.eval_sub,Formal.eval_sub]; rw [sub_eq_iff_eq_add,← add_sub_right_comm,add_comm (d.eval Y),hw,← hv,add_sub_cancel_right])
  rw [Formal.eval_sub,Formal.eval_sub] at hh
  convert hh using 1
  abel

lemma Compatible.axis (h : Compatible n e Y U s) (hn : 1 ≤ n) (hs : Usable B s)
    (i : Fin B.m) (t u : ℕ) (htu : t+u ≤ B.M i) :
    IBox e U (unaryValue B s i t + unaryValue B s i u - unaryValue B s i (t+u)) := by
  obtain ⟨a,b,ha,hb,h₁,h₂,hv,ht⟩ := hs.realized i (by omega : t ≤ B.M i)
  obtain ⟨c,d,hc,hd,h₃,h₄,hw,hu⟩ := hs.realized i (by omega : u ≤ B.M i)
  obtain ⟨f,g,hf,hg,h₅,h₆,hz,he⟩ := hs.realized i htu
  have hlen := width4 hn
  have hx : (a+c-f).eval Y = (g-(b+d)).eval Y := by
    rw [Formal.eval_sub,Formal.eval_add,Formal.eval_sub,Formal.eval_add]
    rw [add_smul,← hv,← hw] at hz
    rw [sub_eq_iff_eq_add,← add_sub_right_comm,add_comm (g.eval Y),hz]
    abel
  have hh := h _ _ ((ha.add hc).sub hf) (hg.sub (hb.add hd))
    ((Formal.length_sub _ _).trans (by have := Formal.length_add a c; omega))
    ((Formal.length_sub _ _).trans (by have := Formal.length_add b d; omega)) hx
  rw [Formal.eval_sub,Formal.eval_add,Formal.eval_sub,Formal.eval_add] at hh
  rw [ht,hu,he]
  convert hh using 1
  abel

#print axioms Compatible.axis
end PairProof
end Cyclic.Orders.NearFour
end
