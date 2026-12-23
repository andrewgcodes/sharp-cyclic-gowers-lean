import OrdersArrayLiftShiftVisit

/-! A family of shifts can be coded by one common list
of bounded signed digits. Coefficients need no size bound,
and the shifts may wrap any number of times. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
variable {G : Model d} {X Y : Sample m → Vec d}
variable {P Q : MvPolynomial (Fin m) ℝ}
variable {x : Vec d}
variable {I : Sample m → Vec d} {z : Sample m} {K : ℝ}
open Rebase (Low ClockTriple word visit)
variable {e N p L : ℕ} {H : Model e} {φ : Vec d → Vec e} {a b c : Vec d}
  {R : Sample m → Vec e → Vec d} {F : Vec d → ℂ}
variable {f : Sample m → ℝ}
variable {a' b' c' : Vec d}
variable {ι : Type} {v : ι → ZMod N} {u : ι → Low p}


structure Placement (m n : ℕ) (v : ι → ZMod N) (u : ι → Low p) where
  digits : ι → Sample m
  integral : ∀ i, Nil.integral (digits i)
  box : ∀ i j, |digits i j| ≤ (2:ℝ)^n
  high : Sample m → ℝ
  low₀ : Sample m → ℝ
  low₁ : Sample m → ℝ
  degree : Depth 0 1 high ∧ Depth 0 1 low₀ ∧ Depth 0 1 low₁
  lifts : ∀ i, ∃ l s t : ℤ, high (digits i) = l ∧ low₀ (digits i) = s ∧ low₁ (digits i) = t ∧
    (l:ZMod N) = v i ∧ lowShift p s t = u i

variable (D : Placement m n v u)

def Placement.wordAt (G : Model d) (a b c : Vec d) (z : Sample m) :=
  realWord G a b c (D.high z) (D.low₀ z) (D.low₁ z)

theorem Placement.filtered (G : Model d) (a b c : Vec d) :
    Filtered G.w 0 (D.wordAt G a b c) :=
  filtered_word G a b c D.degree.1 D.degree.2.1 D.degree.2.2

theorem Placement.actual [NeZero N] [NeZero p] (h : ClockTriple N p G a b c)
    (hF : G.Invariant F) (i : ι) (t : ZMod N) (w : Low p) :
    F (G.mul (D.wordAt G a b c (D.digits i)) (visit G a b c t w)) =
      F (visit G a b c (t+v i) (w+u i)) := by
  obtain ⟨l,s,r,hl,hs,hr,hv,hu⟩ := D.lifts i
  rw [Placement.wordAt,hl,hs,hr,← hv,← hu,translated_decoder h hF]

#print axioms Placement.filtered
#print axioms Placement.actual

end Cyclic.Orders.Joint.ArrayLift
end
