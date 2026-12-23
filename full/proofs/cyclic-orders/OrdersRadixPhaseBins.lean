import OrdersRadixProbeAccuracy
import OrdersFibreNearFourPack

/-! Quantize the fractional part of a turn. Three extra
bits suffice to pass from turn error to chord error for any
real phase, with no dependence on the modulus. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {s k p P : ℕ}
open Crossing (probe probe_mse accurate)
open NearFour.Sweep (Seed site)
variable {I X : Type} [Fintype I] [Fintype X] {T : ℕ} {ε δ : ℝ}
open Rebase (Low)
open Sharp (eps)
variable {n K : ℕ} {D R : Low p → Prop} {β : Low p → ZMod P} {W : Low p → ZMod P → ℂ}
  {A : Low p → ℂ}
variable {lam₀ γ : ℝ} {z : Seed P} {ξ ξ' u u' : ZMod P}
open NearFour.Phase (bin bin_lt bin_mem)
variable {m : ℕ}


abbrev Arc (m : ℕ) := Fin (2^(m+3))

def arc (m : ℕ) (t : ℝ) : Arc m :=
  ⟨bin ((2:ℝ)^(m+3)) t,by
    have he := bin_lt (by positivity : 0 < (2:ℝ)^(m+3)) t
    rw [show (2:ℝ)^(m+3) = ((2^(m+3) : ℕ) : ℝ) by norm_cast,Nat.ceil_natCast] at he
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using he⟩

lemma turn_fract (t : ℝ) : e (Int.fract t) = e t := by
  have he := Gowers.e_int (Int.fract t) ⌊t⌋
  rw [Int.fract,sub_add_cancel] at he
  exact he.symm

theorem arc_close {x y : ℝ} (h : arc m x = arc m y) : ‖e x - e y‖ ≤ eps m := by
  let R := (2:ℝ)^(m+3)
  have hR : 0 < R := by unfold R; positivity
  have he : bin R x = bin R y := congrArg Fin.val h
  have hx := bin_mem hR x
  have hy := bin_mem hR y
  rw [he] at hx
  have hf : |Int.fract x - Int.fract y| ≤ 1/R :=
    abs_le.mpr ⟨by linarith,by linarith⟩
  rw [← turn_fract x,← turn_fract y]
  refine (NearFour.phase_lip _ _).trans
    ((mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ) ≤ 8)).trans_eq ?_)
  rw [eps,show R = 2^m*8 by unfold R; rw [pow_add]; norm_num]
  field_simp

#print axioms turn_fract
#print axioms arc_close

end Cyclic.Orders.Joint.Radix
end
