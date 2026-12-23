import OrdersNoiseShiftReach
import OrdersNetworkNearFourScale

/-! The alphabet may depend on all of the finitely
many possible shifts. The amplitude of a projected noise sample
only depends on the physical dimension and the largest shift. -/
noncomputable section
namespace Cyclic.Orders.Joint.Smoothed
open Finset Denom.Exact
open Cyclic.Orders.NearFour
open Cyclic.Orders.NearFour.Mask
open scoped Classical BigOperators
set_option autoImplicit false
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]
variable {P Q Z X : Law G} {s u : G → Prop} {m n : ℕ} {ε : ℝ}
variable {B T : ℕ} {Z₀ : Law G} {L : ℝ} {C : I → ℕ → G → Prop} {Y : I → Law G}
open Cyclic.Orders.NearFour.Exact.Fresh (Digit Raw intVec intVec_bound intVec_inj intVec_surj card_raw ev_add)
variable {d e r R h t : ℕ}
open NearFour (Vec)
variable {P : Fin d → G} {U : Fin d → Vec e} {W : Fin e → G}


def radius (d h : ℕ) := 20000000*d*h

lemma half (d h : ℕ) :
    (d:ℝ)*(2*h)/(2*radius d h+1) ≤ Mask.slack/2 := by
  unfold radius Mask.slack
  rw [div_le_iff₀ (by positivity)]
  push_cast
  nlinarith [show 0 ≤ (d:ℝ)*h by positivity]

theorem low (P : Fin d → G) (U : Fin d → Vec e) (W : Fin e → G) (h s : ℕ) :
    cap (law P U W (radius d h) (radius e (h*s))) (reachable P U s h) ≤ Mask.slack := by
  apply (hidden P U W _ _ h s).trans
  exact (add_le_add (half d h) (half e (h*s))).trans_eq (add_halves _)

def axes (e : ℕ) (i : Fin e) : Vec e := Pi.single i 1

lemma axes_read (v : Fin e → ℤ) (i : Fin e) :
    ev (axes e) v i = (v i : ℝ) := by
  simp [axes,ev,Finset.sum_apply,Pi.single_apply]

lemma amplitude (U : Fin d → Vec e) (a : Code d e T R) :
    ‖draw U U (axes e) a‖ ≤ ↑(R+1) := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have hx := Int.floor_le (ev U (intVec a.1) i)
  have hy := Int.lt_floor_add_one (ev U (intVec a.1) i)
  have h : |(intVec a.2 i:ℝ)| ≤ R := by
    rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
    exact_mod_cast intVec_bound a.2 i
  rw [draw,Pi.add_apply,axes_read,Pi.sub_apply,carry,Int.cast_sub,Real.norm_eq_abs,abs_le]
  push_cast
  constructor <;> linarith [abs_le.mp h]

#print axioms low
#print axioms amplitude
end Cyclic.Orders.Joint.Smoothed
end
