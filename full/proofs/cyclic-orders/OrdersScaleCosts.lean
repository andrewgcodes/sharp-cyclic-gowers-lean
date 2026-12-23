import OrdersScaleLinked

/-! The two ordinary lifting thresholds depend only on the
input exponents, before choosing the modulus or a chart. -/
noncomputable section
namespace Cyclic.Orders.Joint.Scale
open Finset
open Cube (pr)
open Sharp (eps)
open NearFour (Vec Lifts)
open NearFour.Metric (Close)
open NearFour.Slope (alt4 Quad)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r d n m : ℕ} {G V : Type} [AddCommGroup G] [AddCommGroup V] [Module ℝ V]
open NearFour.ShortGrid (Coeff)
open Rectify (Long Admissible)
open Chart (Data marked)
variable [NeZero p] {K C v : ℕ} {Z : ZMod p → Vec r}
  {π : Vec d →+ G} {f : ZMod p → ZMod p → G} {P : ZMod p × ZMod p → Prop}
  {F : ZMod p → Coeff r →+ G} {U : ZMod p → Coeff r → G}
  {L : ℝ} (A : Data n K C Z)
variable {a b c e w h z : ℕ}

def cutoffBits (v b c n w : ℕ) := w + enlargeCost v n +
  enlargeCost (remaining v b) n + enlargeCost (remaining (remaining v b) c) n

def metricBits (v b c m u : ℕ) := 48*(v+1)+m+7 +
    (48*(remaining v b+1)+u+7) +
    (4*(2*remaining (remaining v b) c+1)+u+6)

def totalBits (v b c a : ℕ) :=
  finalDen (remaining (remaining v b) c)+den v b+den (remaining v b) c+a

def errorBits (v b c m n a u : ℕ) :=
  let i := den v b
  let j := den (remaining v b) c
  let k := finalDen (remaining (remaining v b) c)
  k+j+a+overhead v n m b + (k+i+overhead (remaining v b) n u c) +
    (i+j+(residualCost (remaining (remaining v b) c) n u+1))+2

theorem budget (hw : 1 ≤ w) (hC : (2^cutoffBits v b c n w)^7 ≤ C)
    (hL : 2^metricBits v b c m (secondCost n m w a e) ≤ L)
    (hd : r*d ≤ 2^(48*(v+1))) (h₁ : AffineAt (v+1) b p)
    (h₂ : AffineAt (remaining v b+1) c p) :
    Budget p r d n C m v w a e b c (totalBits v b c a)
      (errorBits v b c m n a (secondCost n m w a e)) L := by
  have hm {i} (hi : i ≤ cutoffBits v b c n w) : (2^i)^7 ≤ C :=
    (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hi) 7).trans hC
  have hl {i} (hi : i ≤ metricBits v b c m (secondCost n m w a e)) : (2:ℝ)^i ≤ L :=
    (pow_le_pow_right₀ (by norm_num) hi).trans hL
  refine ⟨Nat.le_self_pow (Nat.ne_of_gt hw) _,hm ?_,hm ?_,hm ?_,hm ?_,hd,h₁,h₂,
    hl ?_,hl ?_,hl ?_,le_rfl,?_⟩
  all_goals first
    | unfold cutoffBits;omega
    | unfold metricBits;omega
    | simp only [errorBits];omega

#print axioms budget
end Cyclic.Orders.Joint.Scale
end
