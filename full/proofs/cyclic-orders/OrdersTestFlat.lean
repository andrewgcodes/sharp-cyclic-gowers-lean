import OrdersTestWord

/-! Short signed relations suffice for coherence of every
collision. The phase word test has constant tolerance. -/
noncomputable section
namespace Cyclic.Orders.Joint.Test
open Finset
open Sharp (Grid Z phase)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {m n M J : ℕ} {I X W : Type} [Fintype X] [Fintype W]
open Menu (eval cost)
open NearFour.Torsion (turns)
variable [Fintype I]

def Flat (n : ℕ) (A : I → Z m) (f : I → ℝ) :=
  ∀ w : I → ℤ, cost w ≤ n → eval A w = 0 →
    |eval f w - round (eval f w)| ≤ 1/16

lemma positive {t : ℝ} (h : |t-round t| ≤ 1/16) :
    1/2 ≤ (Denom.Scalar.phase t).re := by
  have hh := Denom.Scalar.chord_upper (t-round t)
  rw [Denom.Scalar.phase_period] at hh
  have hx := (Complex.abs_re_le_norm _).trans hh
  rw [Complex.sub_re,Complex.one_re,abs_le] at hx
  linarith only [hx.1,h]

omit [Fintype W] in
theorem aligned (z : W → I) (A : I → Z m) (f : I → ℝ) (h : Flat (n+1+(n+1)) A f) :
    let g := NearFour.Torsion.phase ∘ f
    Aligned (position (n:=n) (A ∘ z) A) (weight (g ∘ z) g) := by
  intro g x y he
  have hv : eval A (word z x - word z y) = 0 := by
    rw [pair_read]
    exact sub_eq_zero.mpr he
  have hw := (cost_sub _ _).trans (Nat.add_le_add (word_cost z x) (word_cost z y))
  have hs := positive (h _ hw hv)
  have h₁ (a : Walk W I n) :
      weight (g ∘ z) g a = Denom.Scalar.phase (f (z a.1)+∑ i, f (a.2 i)) := by
    rw [← Signal.phase_eq,AddChar.map_add_eq_mul,char_sum]
    rfl
  rwa [pair_read,Denom.Scalar.phase_sub,← h₁,← h₁] at hs

#print axioms aligned
end Cyclic.Orders.Joint.Test
end
