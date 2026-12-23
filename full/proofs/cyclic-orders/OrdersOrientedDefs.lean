import OrdersPrivateOffer

/-! Data after sampling and before fixing the public seed.
All six orders of the three roles will be used on these data.
The domain for a word is the live domain, while every correction
may use the larger historical domain. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts Freiman Separate)
open Menu (eval cost Offer shifted)
open Cyclic.Orders.Joint.Dilation (Seed Covers)
open Denom.Exact (IBox)

variable {p : ℕ} [Fact (Nat.Prime p)] {V : Type} [AddCommGroup V] [Module ℝ V]

structure Board (p : ℕ) [Fact (Nat.Prime p)] (V : Type) [AddCommGroup V] [Module ℝ V]
    (u h : ℕ) where
  n : ℕ
  m : ℕ
  l : ℕ
  count : ℕ
  b : ℕ
  t : ℕ
  length : ℕ
  d : ℕ
  bits : ℕ
  D : Point (ZMod p) → Prop
  E : Point (ZMod p) → Prop
  F : Point (ZMod p) → V
  v : Fin count → Point (ZMod p)
  R : ZMod p → ZMod p → Fin count → V
  S : ZMod p → ZMod p → Fin count → V
  T : ZMod p → ZMod p → Fin count → V
  refs : ReferenceData n m l E R S T
  priv : Private n m D F
  U : Seed p u h → Point (ZMod p) → Fin d → V
  valid : ∀ σ z, priv.Valid z b (n+3+2) length t σ (U σ z) bits
  size : 2^(n+3+1) ≤ p
  shift : ∀ z, E z → ∀ i, D (z+v i)
  identity : ∀ z, E z → ∀ i, F z =
    F (z+v i) + R z.2.1 z.2.2 i + S z.1 z.2.2 i + T z.1 z.2.1 i

namespace Board
variable {u h : ℕ} (B : Board p V u h)

def columns (σ : Seed p u h) (z : Point (ZMod p)) (i : Fin B.count) :=
  B.U σ (z+B.v i)

def Request (N : ℕ) (label : Point (ZMod p) → ZMod p) (c : ZMod p) (e : Fin B.count → V) :=
  ∃ T : ZMod p → Prop, eps N ≤ pr T ∧ ∀ σ : Seed p u h, Covers T (2^B.t) σ →
    ∃ v, Offer B.refs.live label (B.columns σ) B.bits c e v

def Limit (N M : ℕ) :=
  1 ≤ N ∧ N ≤ M ∧ B.n+3 ≤ N ∧ B.m ≤ M ∧ B.b ≤ N

def fee (N M : ℕ) := N*((296+70*B.count)*M)

lemma live {z : Point (ZMod p)} (hz : B.refs.live z) : B.E z :=
  (B.refs.cross z (B.refs.subset _ hz)).1.1.1.1

theorem request_of {N M r d r' d' j : ℕ} (h : B.Limit N M)
    (hr : r ≤ B.n) (hd : d ≤ B.m) (hr' : r' ≤ B.n) (hd' : d' ≤ B.m)
    (hj : j ≤ 10) {label : Point (ZMod p) → ZMod p} {c : ZMod p} {e : Fin B.count → V}
    (hh : B.Request (Menu.ticket (B.n+3+2) B.n B.b r d B.n r' d' (B.n+1) B.count j)
      label c e) : B.Request (B.fee N M) label c e := by
  obtain ⟨hN,hM,hn,hm,hb⟩ := h
  obtain ⟨T,hT,h'⟩ := hh
  exact ⟨T,(eps_le (Menu.ticket_rate hN hM hn (by omega) (by omega) hb
    (by omega) (by omega) (hd.trans hm) (hd'.trans hm) (by omega) hj B.count)).trans hT,h'⟩

#print axioms request_of
end Board
end Cyclic.Orders.Joint.Response
end
