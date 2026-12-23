import OrdersRebasePackedKernel

/-! Both tuples are evaluated at the same shifted argument
and use one cutoff. The phase identity is exact over the entire
product of the three cyclic parameters. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rebase
open Finset
open NearFour (Vec AffineLift)
open Nil (integral)
open scoped Classical BigOperators
set_option autoImplicit false
variable {b r s : ℕ} {R : Fin r → Vec b} {a x y : Vec r} {c u v : Vec b} {B : ℝ}
open NearFour.Exact (center center_bound center_congruent)
variable {p N : ℕ}
variable {U : ZMod N → Vec r}
open Shear (CubicForm QuadraticForm Based HasClock value)
variable {V : ZMod N → Vec s} {w : ZMod N → ℂ}


def observed (p : ℕ) (f : ZMod N → ℂ) (t : JointTime N p) : ℂ :=
  (gate t.2 : ℂ) * f (index t)

lemma observed_base (p : ℕ) (f : ZMod N → ℂ) (x : ZMod N) : observed p f (x,0) = f x := by
  rw [observed,gate_zero,index_base,Complex.ofReal_one,one_mul]

theorem packed_guard (p : ℕ) (h : Based B U V w) :
    Common (32*B) (packed p U) (packed p V) (observed p w) := by
  have hg : Common B U V w := ⟨h.one,h.first_box,h.second_box,h.guard⟩
  have hz (t : JointTime N p) : ‖ticks t‖ ≤ 1 :=
    (low_box t.2).trans (by norm_num)
  exact (hg.comp (index (N:=N) (p:=p))).raise (c:=0) (θ:=fun t => gate t.2)
    (by decide : 2 ≤ 2) hz (by simp) ticks_taper (slope p (U 1)) (slope p (V 1)) 0 0

theorem packed_signal (p : ℕ) (F : CubicForm r) (H : QuadraticForm s)
    (U : ZMod N → Vec r) (V : ZMod N → Vec s) (w : ZMod N → ℂ) :
    signal (shiftCubic (slope p (U 1)) 0 0 F) (shiftQuadratic (slope p (V 1)) 0 0 H)
      (packed p U) (packed p V) (observed p w) = observed p (value F H U V w) :=
  shifted_signal (slope p (U 1)) (slope p (V 1)) 0 0 0 F H
    (U ∘ index) (V ∘ index) (ticks (p:=p) (N:=N)) (fun t => gate t.2) (w ∘ index)

#print axioms observed_base
#print axioms packed_guard
#print axioms packed_signal

end Cyclic.Orders.Joint.Rebase
end
