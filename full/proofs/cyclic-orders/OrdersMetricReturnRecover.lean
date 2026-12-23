import OrdersMetricReturnRadius

/-! The matched row set is already contained in
the rows of popular original agreement. Select the frozen
column there, and return to the same original triple domain. -/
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
open ScaledPair (Extension unrow)
variable {v h a c : ℕ} {E : Point (ZMod p) → Prop} {i : Fin 3} {f₀ : ZMod p → ZMod p → G}


variable {h₀ h₁ : ℕ}

def ColumnAt (π : Vec r →+ G) (g : V →+ G) (E : Point (ZMod p) → Prop)
    (i : Fin 3) (f₀ : ZMod p → ZMod p → G) (m h₀ c : ℕ) :=
  ∀ (y : ZMod p) (S : ZMod p → Prop), eps h₀ ≤ pr S →
    (∀ x, S x → Response.Refine.shadow E i x y) →
    ∃ (Q : ZMod p → Prop) (M a : ℕ) (Z : ZMod p → Vec a) (C : V) (L : Vec a →ₗ[ℝ] V),
      (∀ x, Q x → S x) ∧ eps c ≤ pr Q ∧ 1 ≤ M ∧ M ≤ 2^c ∧ Lifts c Z ∧
      ∀ x, Q x → Close π (2^(m+c)) (M • f₀ x y - g (C+L (Z x)))

theorem recover_pair
    (A : Extension π v h m E i f₀)
    {X : Surface j e B (fun x => q • unrow A.g x) U T}
    (W : Matched π g X b d) (ht : ∀ x, T x → ScaledPair.rows A.S h₁ x)
    (hs : 1 ≤ h₁) (hcol : ColumnAt π g E i f₀ m h₀ c)
    (hprice : 4*((b+h₁)+(j+n)) ≤ h₀) (hq : 1 ≤ q)
    (hb : b ≤ k) (he : e ≤ k) (hn : n ≤ k) (hr : r+d ≤ 2^k) (hc : c ≤ k)
    (hv : v ≤ k) (hm : m ≤ k) (hl : h₀ ≤ k) (hq' : q ≤ 2^k) :
    Nonempty (OnTriples π g E i f₀ (5*k+14) d) := by
  obtain ⟨y,S,hS,hx⟩ := W.twin ht hs
  obtain ⟨D,M,a,Z,C,L,hd,hD,hM,hM',hZ,hY⟩ := hcol y S ((eps_le hprice).trans hS)
    (fun x h => ScaledPair.supported (A.same _ (hx x h).2.1).1)
  let live x z := A.S (x,z) ∧ (X.s x).own z = (X.s x).own y ∧ B.tag z = B.tag y
  have hE : eps (c+h₀) ≤ pr (fun z : Pair p => D z.1 ∧ live z.1 z.2) := by
    apply Return.join D (fun x z => D x ∧ live x z) hD
    intro x h
    exact (eps_le hprice).trans ((hx x (hd x h)).2.2.trans (pr_mono fun z he => ⟨h,he⟩))
  have ht : W.D*B.D*q ≤ 2^(3*k) := by
    rw [show 3*k = k+k+k by omega,pow_add,pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (W.hi.trans (Nat.pow_le_pow_right (by decide) hb))
      (B.bound.trans (Nat.pow_le_pow_right (by decide) hn))) hq'
  have hl' := hM'.trans (Nat.pow_le_pow_right (by decide) hc)
  have hm' := B.size.trans (hn.trans Nat.lt_two_pow_self.le)
  refine on_set A W y Z hZ C L hM hq hE ?_ (by omega) (by omega) (by omega) ?_
    (total_bound hr hm' he hb (by omega) ht hl')
  · intro x z hz
    have hu := hx x (hd x hz.1)
    exact ⟨hu.1,hz.2.1,hu.2.1,hz.2.2.1,hz.2.2.2,hY x hz.1⟩
  apply (Nat.mul_le_mul hl' ht).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms recover_pair

end Cyclic.Orders.Joint.MetricWord
end
