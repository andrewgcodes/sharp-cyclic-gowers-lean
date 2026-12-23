import OrdersArrayLiftSamplePower

/-! At any integer exponent divisible by the original
period, the real power is a lattice element. This includes
negative multiples and requires no choice of a positive lift. -/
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


theorem power_period (h : G.Linear N a) (l : ℤ) :
    Nil.integral (G.powerReal a ((N:ℝ)*l)) := by
  obtain ⟨i,j,rfl⟩ : ∃ i j : ℕ, l = (i:ℤ)-j := ⟨l.toNat,(-l).toNat,by omega⟩
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,mul_sub,← Nat.cast_mul,
    ← Nat.cast_mul,power_difference,G.pow_mul,G.pow_mul a N j]
  exact G.mul_integral (G.pow_integral h i) (G.inv_integral (G.pow_integral h j))

lemma lift_exponent [NeZero N] {v : ZMod N} {l : ℤ} (he : (l:ZMod N) = v) :
    ∃ j : ℤ, (l:ℝ) = v.val + (N:ℝ)*j := by
  obtain ⟨j,hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (v.val:ℤ) l N).mp (by simp [he])
  refine ⟨j,?_⟩
  have hh : (l:ℝ)-v.val = (N:ℝ)*j := by exact_mod_cast hj
  linarith only [hh]

theorem power_coset [NeZero N] (h : G.Linear N a) {v : ZMod N} {l : ℤ}
    (he : (l:ZMod N) = v) : G.EquivMod (G.orbit a v) (G.powerReal a (l:ℝ)) := by
  obtain ⟨j,hj⟩ := lift_exponent he
  rw [hj,G.powerReal_add,G.powerReal_nat]
  exact G.equiv_mul (power_period h j) _

#print axioms power_period
#print axioms lift_exponent
#print axioms power_coset

end Cyclic.Orders.Joint.ArrayLift
end
