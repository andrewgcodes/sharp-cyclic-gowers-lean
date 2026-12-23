import OrdersPlaneStages

/-! Choose three successive restrictions before either the
word horizon or the recurrence exponent. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response.Return.Anchored.Plan
open Sharp (eps)
open Cyclic.Orders.Joint.Scale (remaining AffineAt)
open Cyclic.Orders.Joint.Response.Board.Chosen.Clocks (probeCost)
open scoped Classical BigOperators
set_option autoImplicit false
variable {B H u v N K t b : ℕ}

def secondDensity (B u v : ℕ) := nextRate B u v
def thirdDensity (B u v : ℕ) := nextRate B u (secondDensity B u v)
def top (B u v : ℕ) := (rates u (thirdDensity B u v)).N

structure Sequence (H u : ℕ) where
  first : Stage H u
  second : Stage H u
  third : Stage H u
  continues : first.output ≤ second.v
  ends : second.output ≤ third.v

def sequence (B u v H : ℕ) (hH : 1 ≤ H) : Sequence H (u*H) :=
  ⟨stage B u v H hH,stage B u (secondDensity B u v) H hH,
    stage B u (thirdDensity B u v) H hH,
    next_le B u v hH,next_le B u (secondDensity B u v) hH⟩

lemma wide_enough (B u v : ℕ) :
    12307*(v+2*u+12)+2*u+12 ≤ top B u v := by
  have h : v ≤ thirdDensity B u v := (prior B u v).trans (prior B u _)
  unfold top rates
  dsimp only
  omega

lemma scale_inputs (B u v : ℕ) (hH : 1 ≤ H) :
    let A := sequence B u v H hH
    A.first.N ≤ top B u v*H ∧ A.second.N ≤ top B u v*H ∧ A.third.N = top B u v*H ∧
    v*H ≤ A.first.v ∧ v*H ≤ A.second.v ∧ v*H ≤ A.third.v := by
  have h₁ : v ≤ secondDensity B u v := prior B u v
  have h₂ : secondDensity B u v ≤ thirdDensity B u v := prior B u _
  have h₃ : (rates u (secondDensity B u v)).N ≤ top B u v := by
    simp only [top,rates]
    omega
  exact ⟨Nat.mul_le_mul_right _ (wide_enough B u v),Nat.mul_le_mul_right _ h₃,rfl,
    le_rfl,Nat.mul_le_mul_right _ h₁,Nat.mul_le_mul_right _ (h₁.trans h₂)⟩

def Supports (B : ℕ) :=
  ∀ i : ℕ, 1 ≤ i → ∃ R : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], R ≤ p →
    let b₁ := B*(i+1)
    AffineAt (i+1) b₁ p ∧ AffineAt (remaining i b₁+1) (B*(remaining i b₁+1)) p

lemma Supports.threshold (h : Supports B) (u v : ℕ) (hH : 1 ≤ H) :
    ∃ R : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], R ≤ p → (stage B u v H hH).LiftsAt p := by
  let R := rates u v
  exact h (cost₁ (R.N*H) (u*H) (R.s*H)) (by unfold cost₁ Joint.Scale.paired;omega)

namespace Sequence
variable (A : Sequence H u)

def bits := A.first.bits + A.second.bits + A.third.bits
def cut := A.first.cut + A.second.cut + A.third.cut

def eligible (p : ℕ) [NeZero p] :=
  A.first.LiftsAt p ∧ A.second.LiftsAt p ∧ A.third.LiftsAt p
end Sequence

theorem threshold (h : Supports B) (u v : ℕ) (hH : 1 ≤ H) :
    ∃ R : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], R ≤ p → (sequence B u v H hH).eligible p := by
  obtain ⟨R,hR⟩ := h.threshold u v hH
  obtain ⟨R',hR'⟩ := h.threshold u (secondDensity B u v) hH
  obtain ⟨R'',hR''⟩ := h.threshold u (thirdDensity B u v) hH
  exact ⟨max R (max R' R''),fun {_} _ hp =>
    ⟨hR (by omega),hR' (by omega),hR'' (by omega)⟩⟩

#print axioms threshold
end Cyclic.Orders.Joint.Response.Return.Anchored.Plan
end
