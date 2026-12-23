import OrdersArrayLiftPowerCommute

/-! Evaluate a commuting clock triple at three real
exponents. Its restriction to integer triples respects
addition and multiplication exactly. -/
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


def realWord (G : Model d) (a b c : Vec d) (s t u : ℝ) :=
  G.mul (G.mul (G.powerReal a s) (G.powerReal b t)) (G.powerReal c u)

theorem realWord_nat (G : Model d) (a b c : Vec d) (i j k : ℕ) :
    realWord G a b c i j k = word G a b c i j k := by
  rw [realWord,G.powerReal_nat,G.powerReal_nat,G.powerReal_nat,word]

theorem realWord_add (h : ClockTriple N p G a b c) (i j k l v w : ℤ) :
    realWord G a b c ((i:ℝ)+l) ((j:ℝ)+v) ((k:ℝ)+w) =
      G.mul (realWord G a b c i j k) (realWord G a b c l v w) := by
  have hb := power_commutes h.first.symm j l
  have hc := commute_pair (power_commutes h.second.symm k l) (power_commutes h.low.symm k v)
  unfold realWord
  rw [exchange hc,exchange hb,G.powerReal_add,G.powerReal_add,G.powerReal_add]

theorem filtered_word {g h : Sample m → ℝ} (G : Model d) (a b c : Vec d)
    (hf : Depth 0 1 f) (hg : Depth 0 1 g) (hh : Depth 0 1 h) :
    Filtered G.w 0 (fun z => realWord G a b c (f z) (g z) (h z)) :=
  filtered_mul G (filtered_mul G (filtered_power G a hf) (filtered_power G b hg))
    (filtered_power G c hh)

#print axioms realWord_nat
#print axioms realWord_add
#print axioms filtered_word

end Cyclic.Orders.Joint.ArrayLift
end
