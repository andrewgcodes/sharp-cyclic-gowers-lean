import OrdersArrayLiftIntegerWord

/-! Split signed exponents into their residue and period
parts simultaneously. Collect the period factors on the right
before using the quotient relation. -/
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


lemma low_linear (h : ClockTriple N p G a b c) : G.Linear p b ∧ G.Linear p c := by
  have hb := (h.period 0 p 0).mpr ⟨dvd_zero _,dvd_refl _,dvd_zero _⟩
  have hc := (h.period 0 0 p).mpr ⟨dvd_zero _,dvd_zero _,dvd_refl _⟩
  simpa only [word,Model.pow_zero,Model.zero_mul,Model.mul_zero,Model.Linear] using And.intro hb hc

theorem realWord_period (h : ClockTriple N p G a b c) (i j k : ℤ) :
    Nil.integral (realWord G a b c ((N:ℝ)*i) ((p:ℝ)*j) ((p:ℝ)*k)) :=
  G.mul_integral (G.mul_integral (power_period h.main_period.1 i)
    (power_period (low_linear h).1 j)) (power_period (low_linear h).2 k)

theorem reduce_clocks [NeZero N] [NeZero p] (h : ClockTriple N p G a b c)
    (v : ZMod N) (u : Low p) {l i j : ℤ} (hl : (l:ZMod N) = v)
    (hi : (i:ZMod p) = u 0) (hj : (j:ZMod p) = u 1) :
    G.EquivMod (visit G a b c v u) (realWord G a b c l i j) := by
  obtain ⟨r,hr⟩ := lift_exponent hl
  obtain ⟨s,hs⟩ := lift_exponent hi
  obtain ⟨t,ht⟩ := lift_exponent hj
  have he := realWord_add h v.val (u 0).val (u 1).val (N*r) (p*s) (p*t)
  simp only [Int.cast_natCast,Int.cast_mul,realWord_nat] at he
  rw [hr,hs,ht,he]
  exact G.equiv_mul (realWord_period h r s t) _

#print axioms low_linear
#print axioms realWord_period
#print axioms reduce_clocks

end Cyclic.Orders.Joint.ArrayLift
end
