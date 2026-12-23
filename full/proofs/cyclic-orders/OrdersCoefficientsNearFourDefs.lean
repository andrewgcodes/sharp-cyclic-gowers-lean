import OrdersNearFourSlopeDefs
import OrdersOrderedNearFourDefs
import OrdersOrderedGraph
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Approximation by an exact graph. The additive map carrying the
errors is arbitrary. In particular it may have periods, and its image
may have infinite index in the target. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

variable {H V G : Type} [AddCommGroup H] [NormedAddCommGroup V] [AddCommGroup G]

def Close (π : V →+ G) (R : ℝ) (x : G) : Prop := ∃ z, ‖z‖ ≤ R ∧ π z = x

lemma Close.neg {π : V →+ G} {R : ℝ} {x : G} (h : Close π R x) : Close π R (-x) := by
  obtain ⟨z,hz,rfl⟩ := h
  exact ⟨-z,by rwa [norm_neg],map_neg _ _⟩

lemma Close.mono {π : V →+ G} {R S : ℝ} {x : G} (h : Close π R x) (hle : R ≤ S) :
    Close π S x := by
  obtain ⟨z,hz,rfl⟩ := h
  exact ⟨z,hz.trans hle,rfl⟩

lemma Close.add {π : V →+ G} {R S : ℝ} {x y : G} (hx : Close π R x) (hy : Close π S y) :
    Close π (R+S) (x+y) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  exact ⟨a+b,(norm_add_le _ _).trans (add_le_add ha hb),map_add _ _ _⟩

lemma Close.nsmul {π : V →+ G} {R : ℝ} {x : G} (h : Close π R x) (D : ℕ) :
    Close π (D*R) (D • x) := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨D • a,(norm_nsmul_le).trans (mul_le_mul_of_nonneg_left ha
    (Nat.cast_nonneg _)),map_nsmul _ _ _⟩

def balls (π : V →+ G) : Balls G where
  near t := Close π t
  zero _ := ⟨0,by rw [norm_zero]; positivity,map_zero _⟩
  inv := fun h => h.neg
  mono := fun h hx => hx.mono (Nat.cast_le.mpr h)
  triangle := by
    intro a b x y hx hy
    rw [Nat.cast_add]
    exact hx.add hy

def Good (π : V →+ G) (S : H → Prop) (f : H → G) (q : H × H × H) :=
  Slope.Quad S q ∧ Close π 1 (Slope.alt4 f q)

def Snap : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ R : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], R ≤ p →
    ∀ {G : Type} [AddCommGroup G] {d : ℕ}, d ≤ 2^(A*n) →
    ∀ (π : Vec d →+ G) (S : ZMod p → Prop) (f : ZMod p → G),
      eps (A*n) ≤ Cube.pr (Good π S f) →
      ∃ (T : ZMod p → Prop) (g : ZMod p → G), (∀ x, T x → S x) ∧
        eps (C*n) ≤ Cube.pr (Quadruples T g) ∧
        ∀ x, T x → Close π ((2:ℝ)^(C*n)) (f x - g x)

end Cyclic.Orders.NearFour.Metric
end
