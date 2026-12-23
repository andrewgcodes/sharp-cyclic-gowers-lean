import OrdersScaledGridPrepare

/-! A fixed list of generators and one error map
give a family of neighborhoods. The same list is used in all
interval identities. -/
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
structure Control (G : Type) [AddCommGroup G] where
  r : ℕ
  d : ℕ
  π : Vec r →+ G
  col : Fin d → G

def Small (e : ℕ) (U : Control G) (x : G) := NearBox U.π (2^e) U.col e x

variable {U : Control G} {x y : G}

lemma Small.mono (hx : Small e U x) (hn : e ≤ n) : Small n U x :=
  ScaledPair.NearBox.weaken hx hn hn

lemma box_add (hx : Small e U x) (hy : Small e U y) : Small (e+1) U (x+y) :=
  ScaledPair.NearBox.sum hx hy

lemma box_sub (hx : Small e U x) (hy : Small e U y) : Small (e+1) U (x-y) :=
  ScaledPair.NearBox.diff hx hy

#print axioms box_add
end

/-! Use the same witness for each positive argument
of a fixed axis. Different valid word decompositions give
values differing by a controlled error. -/
section
structure Slot (p j : ℕ) (G : Type) where
  own : ZMod p → Tag j
  other : ZMod p → Tag j × Tag j
  F : ZMod p → G
  J : ZMod p → G

variable [NeZero p] {Y : ZMod p → Vec r} {U : Control G}

def Compatible (n e : ℕ) (Y : ZMod p → Vec r) (U : Control G) (s : Slot p j G) : Prop :=
  ∀ a b : W p, a.Valid s.own → b.Valid s.other → a.length ≤ 2^(4*n) → b.length ≤ 2^(4*n) →
    a.eval Y = b.eval Y → Small e U (a.eval s.F + b.eval s.J)

def Realized (n : ℕ) (Y : ZMod p → Vec r) (s : Slot p j G) (v : Vec r) (h : G) :=
  ∃ a b : W p, a.Valid s.own ∧ b.Valid s.other ∧ a.length ≤ 2^n ∧ b.length ≤ 2^n ∧
    a.eval Y + b.eval Y = v ∧ h = a.eval s.F - b.eval s.J

def Usable (B : AxisFamily n Y) (s : Slot p j G) :=
  ∀ i t, t ≤ B.M i → WordSplit n Y s.own s.other (t • B.v i)

def unaryValue (B : AxisFamily n Y) (s : Slot p j G) (i : Fin B.m) (t : ℕ) :=
  if t = 0 then (0:G)
  else if h : ∃ h : G, Realized n Y s (t • B.v i) h then Classical.choose h else 0

variable {B : AxisFamily n Y} {s : Slot p j G}

lemma unary_zero (B : AxisFamily n Y) (s : Slot p j G) (i : Fin B.m) :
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
    {v : Vec r} {x y : G} (hx : Realized n Y s v x) (hy : Realized n Y s v y) :
    Small e U (x-y) := by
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
    Small e U (unaryValue B s i t + unaryValue B s i u - unaryValue B s i (t+u)) := by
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
end

end Cyclic.Orders.Joint.MetricWord
end
