import OrdersShearOrbit

/-! An input for the two tensor factors has one common
guard. It includes an original clock, so the least period
is controlled even if the resulting signal is constant. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)
open Gowers
variable {s : ℕ} {B : ℝ} {a b : ℂ} {X Y : Vec r} {U V : Vec s}
open NearFour (AffineLift)
variable {N : ℕ} {u : ZMod N → Vec r} {v : ZMod N → Vec s}
open Control.Period (phase_norm)
variable {w : ZMod N → ℂ}


structure Based (B : ℝ) (u : ZMod N → Vec r) (v : ZMod N → Vec s)
    (w : ZMod N → ℂ) : Prop where
  one : 1 ≤ B
  first : AffineLift u
  second : AffineLift v
  clock : HasClock u
  first_box : ∀ x, ‖u x‖ ≤ B
  second_box : ∀ x, ‖v x‖ ≤ B
  guard : ∀ x y, PairGuard B (u x) (u y) (v x) (v y) (w x) (w y)

def value (F : CubicForm r) (H : QuadraticForm s)
    (u : ZMod N → Vec r) (v : ZMod N → Vec s) (w : ZMod N → ℂ) (x : ZMod N) :=
  w x * e (F (u x) (u x) (u x) + H (v x) (v x))

lemma sensitivity_nonneg (hB : 1 ≤ B) (r s : ℕ) : 0 ≤ sensitivity r s B :=
  mul_nonneg ((by norm_num : (0:ℝ) ≤ 2).trans (jointRate_ge 3 r 2 s hB)) (Nat.cast_nonneg _)

theorem Based.disk (h : Based B u v w) (F : CubicForm r) (H : QuadraticForm s) :
    Bdd (value F H u v w) := by
  intro x
  rw [value,norm_mul,phase_norm,mul_one]
  exact (h.guard x x).1

theorem Based.compare [NeZero N] (h : Based B u v w) (F : CubicForm r)
    (H : QuadraticForm s) (x y : ZMod N) :
    let M := combined r s
    let z := jointPoint F H (u 1) (v 1)
    ‖value F H u v w x - value F H u v w y‖ ≤
      sensitivity r s B * M.dist (M.orbit z x) (M.orbit z y) := by
  dsimp only
  rw [norm_sub_rev,← (combined r s).dist_congr
    (point_orbit F H h.first h.second x) (point_orbit F H h.first h.second y)]
  exact common_dist h.one (h.first_box x) (h.first_box y) (h.second_box x) (h.second_box y)
    (h.guard x y) F H

#print axioms sensitivity_nonneg
#print axioms Based.disk
#print axioms Based.compare

end Cyclic.Orders.Joint.Shear
end
