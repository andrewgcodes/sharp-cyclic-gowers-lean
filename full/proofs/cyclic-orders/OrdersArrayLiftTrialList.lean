import OrdersArrayLiftDigitLine

/-! The first digit selects a position in a progression.
The others select a single extra shift or no shift at all.
The progression length does not enter the digit count. -/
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
variable {B : Type} [AddCommGroup B]


def trialDigits (j : ℤ) (i : Option (Fin m)) : Fin (m+1) → ℤ :=
  Fin.cons j (fun r => if i = some r then 1 else 0)

def selected (s : Fin m → B) : Option (Fin m) → B
  | none => 0
  | some r => s r

theorem trialDigits_box (j : ℤ) (hj : |(j:ℝ)| ≤ (2:ℝ)^n) (i : Option (Fin m)) :
    ∀ r, |(trialDigits j i r : ℝ)| ≤ (2:ℝ)^n := by
  intro r
  refine Fin.cases ?_ (fun a => ?_) r
  · simpa only [trialDigits,Fin.cons_zero] using hj
  simp only [trialDigits,Fin.cons_succ]
  split
  · simpa only [Int.cast_one,abs_one] using
      (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=n))
  simp

theorem trialDigits_value (x y : B) (s : Fin m → B) (j : ℤ) (i : Option (Fin m)) :
    digitLine x (Fin.cons y s) (trialDigits j i) = x + j • y + selected s i := by
  rw [digitLine,Fin.sum_univ_succ,← add_assoc]
  simp only [trialDigits,Fin.cons_zero,Fin.cons_succ]
  cases i with
  | none => simp [selected]
  | some r =>
    rw [Finset.sum_eq_single r]
    · simp [selected]
    · intro a _ ha
      simp [Ne.symm ha]
    simp

def Placement.trials [NeZero N] [NeZero p]
    (J : ι → ℤ) (hJ : ∀ i, |(J i : ℝ)| ≤ (2:ℝ)^n) (sel : ι → Option (Fin m))
    (s w : ZMod N) (h : Fin m → ZMod N) (x y : Low p) (l : Fin m → Low p) :
    Placement (m+1) n (fun i => s + J i • w + selected h (sel i))
      (fun i => x + J i • y + selected l (sel i)) :=
  Placement.affine (fun i => trialDigits (J i) (sel i))
    (fun i => trialDigits_box (J i) (hJ i) (sel i))
    s (Fin.cons w h) x (Fin.cons y l)
    (fun i => trialDigits_value s w h (J i) (sel i))
    (fun i => trialDigits_value x y l (J i) (sel i))

#print axioms trialDigits_box
#print axioms trialDigits_value
#print axioms Placement.trials

end Cyclic.Orders.Joint.ArrayLift
end
