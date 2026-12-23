import OrdersCoupledIntersection
import OrdersRectNearFourSample
import OrdersFixedWordsFirst

/-! Work inside an arbitrary subset of the labels but
price its density in the original product law. The multiplier
is uniform on the selected family. -/
noncomputable section
namespace Cyclic.Orders.Joint.ScaledPair
open Finset Denom.Exact
open Ordered (Idx pr_bij)
open NearFour (Vec Formal)
open NearFour.Metric (Close)
open Cube (pr pr_mono pr_partial)
open Sharp (eps)
open Drop (Trio move total assemble)
open scoped Classical BigOperators
set_option autoImplicit false
variable {G I X : Type} [AddCommGroup G] [Fintype I] [AddCommGroup I] [Fintype X] [Nonempty X]
    {m n j k d e r l b A C t s a : ℕ}
    {π : Vec r →+ G} {W : Fin e → G}


def Pass (π : Vec r →+ G) (l m : ℕ) (P : X → Fin d → G) (W : Fin e → G)
    {j : ℕ} (U : Fin j → G) (D : ℕ) (v : Fin k → X) :=
  ∀ x, (∀ i, ∃ y z, IBox l (P (v i)) y ∧ IBox l W z ∧ Close π (2^l) (x-(y+z))) →
    NearBox π (2^m) U m (D • x)

def Family (π : Vec r →+ G) (k l m n d e C : ℕ) : Prop :=
  ∀ {X : Type} [Fintype X] [Nonempty X], ∀ (P : X → Fin d → G) (W : Fin e → G),
    ∃ (j : ℕ) (U : Fin j → G) (D : ℕ), j ≤ C ∧ 1 ≤ D ∧ D ≤ 2^n ∧
      9/10 ≤ pr (fun v : Fin k → X => Pass π l m P W U D v)

theorem family (b A : ℕ) (hb : 1 ≤ b) :
    ∃ C N : ℕ, 1 ≤ C ∧ ∀ {n t : ℕ}, N ≤ n → 2 ≤ t → t ≤ n → n ≤ t^b →
    ∀ {G : Type} [AddCommGroup G] {r d e : ℕ}, r ≤ 2^(A*n) → d ≤ A*n^3 → e ≤ A*n^4 →
    ∀ π : Vec r →+ G, Family π (1+8*b) (A*n) (C*n) n d e (C*(1+e+d*t)) := by
  obtain ⟨C,N,hC,h⟩ := Coupled.intersection b hb A
  refine ⟨C,N,hC,?_⟩
  intro n t hn ht htn hnt G _ r d e hr hd he π X _ _ P W
  obtain ⟨j,hj,U,D,hD,hD',hu⟩ := h hn ht htn hnt hr hd he π P W
  exact ⟨j,U,D,hj,hD,hD',(by norm_num : (9:ℝ)/10 ≤ 99/100).trans hu⟩

open Counting
lemma capacities (hk : 0 < k) (h : Family π k l m n d e C) (Q : X → Prop)
    (P : X → Fin d → G) (W : Fin e → G) :
    ∃ (j : ℕ) (U : Fin j → G) (D : ℕ), j ≤ C ∧ 1 ≤ D ∧ D ≤ 2^n ∧
      (eps 1 * pr Q ^ k ≤ pr (fun v : Fin k → X =>
        (∀ i, Q (v i)) ∧ Pass π l m P W U D v)) := by
  by_cases hx : ∃ x, Q x
  · let _ : Nonempty {x // Q x} := ⟨⟨_,hx.choose_spec⟩⟩
    obtain ⟨j,U,D,hj,hD,hD',hh⟩ := h (fun i : {x // Q x} => P i.val) W
    refine ⟨j,U,D,hj,hD,hD',NearFour.Three.sample_transfer Q _ ?_⟩
    exact hh.trans (pr_mono fun v hv => ⟨fun i => (v i).property,hv⟩)
  · push Not at hx
    refine ⟨0,0,1,Nat.zero_le _,le_rfl,Nat.one_le_two_pow,?_⟩
    have hz : pr Q = 0 := by simp [Cube.pr_num,num,hx]
    rw [hz,zero_pow hk.ne',mul_zero]
    exact (Cube.pr_range _).1

#print axioms family
#print axioms capacities

end Cyclic.Orders.Joint.ScaledPair
end
