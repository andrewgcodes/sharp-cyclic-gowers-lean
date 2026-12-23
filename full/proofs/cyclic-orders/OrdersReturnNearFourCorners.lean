import OrdersReturnNearFourSide
import OrdersReturnNearFourStack
import OrdersReturnNearFourSharedDefs
import OrdersBracketNearFour

/-! Keep the original cube of independent samples. Each role is
independent of its two partners and all six new samples before any
event restriction. Thus all three applications of the observation
lemma may restrict the very same event. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Sharp
open Cube (pr pr_mono)
open scoped Classical BigOperators
set_option autoImplicit false
namespace PairProof
variable {n l j r s m d p b t e k A C L : ℕ}
variable {H X Y V : Type}

open Rect (Tri Box Samples rot allCorners)
abbrev Others (H : Type) := (H × H) × Samples H

def rotateAt (H : Type) : Fin 3 → Tri H ≃ Tri H :=
  ![Equiv.refl _,rot,rot.symm]

def cornerAxes (H : Type) (i : Fin 3) : Box H ≃ H × Others H :=
  (Equiv.prodCongr (rotateAt H i) (Equiv.refl (Samples H))).trans (Equiv.prodAssoc ..)

def owner (P Q R : Tags p j) : Fin 3 → Tags p j := ![P,Q,R]

def second (P Q R : Tags p j) : Fin 3 → Others (ZMod p) → ZMod p → Joint j :=
  ![fun z => other P Q R z.1.1 z.1.2 z.2.1.1 z.2.1.2,
    fun z => other Q R P z.1.1 z.1.2 z.2.2.1.1 z.2.2.1.2,
    fun z => other R P Q z.1.1 z.1.2 z.2.2.2.1 z.2.2.2.2]

variable [NeZero p] {F : ZMod p → ZMod p → ℝ} {Y : ZMod p → Vec r}

def part₁ (h : TripleTest j l e d F Y) (i : Fin 3) (z : Box (ZMod p)) :=
  owner h.tag₁ h.tag₂ h.tag₃ i (cornerAxes _ i z).1
def part₂ (h : TripleTest j l e d F Y) (i : Fin 3) (z : Box (ZMod p)) :=
  second h.tag₁ h.tag₂ h.tag₃ i (cornerAxes _ i z).2

def SplitEvent (h : TripleTest j l e d F Y) (B : AxisFamily n Y) (z : Box (ZMod p)) :=
  allCorners h.E z ∧ ∀ i a t, t ≤ B.M a →
    WordSplit n Y (part₁ h i z) (part₂ h i z) (t • B.v a)

def CornerStage : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, A ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ {p r j l e d : ℕ} [Fact (Nat.Prime p)], j ≤ A*n →
    ∀ {F : ZMod p → ZMod p → ℝ} {Y : ZMod p → Vec r},
      Lifts (A*n) Y → StableGrid (A*n) Y → ∀ h : TripleTest j l e d F Y,
      ∃ B : AxisFamily (C*n) Y, eps (C*n) ≤ pr (SplitEvent h B)

theorem corners (h₁ : ThreeShared) (h₂ : AnchorBridge) : CornerStage := by
  intro A hA
  obtain ⟨K,hK,hk⟩ := h₁ (64*A) (by omega)
  obtain ⟨C,hC,hc⟩ := h₂ K (by omega)
  refine ⟨C,by omega,?_⟩
  intro n hn p r j l e d _ hj F Y hY hs h
  obtain ⟨G⟩ := ShortGrid.split_at
    (by have := Nat.le_mul_of_pos_left n hA; omega : 1 ≤ A*n) hY hs
  have ha : A*n ≤ 64*A*n := Nat.mul_le_mul_right _ (by omega)
  have hb : 16*(A*n) ≤ 64*A*n := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  have hw (x i) : (G.T x i).natAbs ≤ 2^(64*A*n) := by
    have ht := G.bound x i
    rw [Int.abs_eq_natAbs] at ht
    exact le_trans (by exact_mod_cast ht : (G.T x i).natAbs ≤ 2^(16*(A*n))) (power_mono hb)
  have hE : eps (64*A*n) ≤ pr (allCorners h.E) := by
    have hx := (pow_le_pow_left₀ (eps_pos j).le h.pop 64).trans (Rect.simultaneous h.E)
    rw [← eps_pow,Nat.mul_comm] at hx
    exact (eps_le (by rw [mul_assoc];omega)).trans hx
  have htag : Fintype.card (Tag j) ≤ 2^(64*A*n) :=
    (Fintype.card_fin _).le.trans (power_mono (hj.trans ha))
  have hother : Fintype.card (Joint j) ≤ 2^(64*A*n) := by
    simp only [Joint,Tag,Fintype.card_prod,Fintype.card_fin,← pow_add]
    exact power_mono (by omega)
  obtain ⟨S,E',hS,hsz,sub,hp,hw'⟩ := hk _ hn (hY.size.trans ha) G.T (reg_mono G.regular hb)
    hw htag hother _ hE (cornerAxes _) (owner h.tag₁ h.tag₂ h.tag₃) (second h.tag₁ h.tag₂ h.tag₃)
  have hh : 64*A*n ≤ K*n := Nat.mul_le_mul_right _ hK
  have bound (i z) : (Cube.values (part₁ h i z)).card ≤ 2^(A*n) :=
    (card_le_univ _).trans (by rw [Fintype.card_fin]; exact power_mono hj)
  obtain ⟨B,E'',hsub,hpop,hb'⟩ := hc _ hn (lift_up hY (ha.trans hh)) (ha.trans hh)
    (hb.trans hh) G S hS hsz E' hp (part₁ h) (part₂ h) bound hw'
  exact ⟨B,hpop.trans (pr_mono fun z hz => ⟨sub z (hsub _ hz),fun i => hb' i z hz⟩)⟩

#print axioms corners
end PairProof
end Cyclic.Orders.NearFour
end
