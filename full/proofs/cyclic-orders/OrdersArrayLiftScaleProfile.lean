import OrdersArrayLiftTrialList

/-! An increase in the number of bits per digit changes the
constant in each cumulative layer bound. The largest change occurs
at level one, and the exponent of the original scale stays fixed. -/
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
variable {B A' n' : ℕ}


theorem profile.enlarge (h : profile w k A n) (ha : A ≤ A') (hn : n ≤ n') :
    profile w k A' n' :=
  fun i hi hik => (h i hi hik).trans (Nat.mul_le_mul ha (Nat.pow_le_pow_left hn _))

theorem profile.scale_back (h : profile w k A (B*n)) (hb : 1 ≤ B) :
    profile w k (A*B^(k-1)) n := by
  intro i hi hik
  refine (h i hi hik).trans ?_
  rw [mul_pow,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right hb (show k-i ≤ k-1 by omega)))

def placedCost (k A B : ℕ) := layerCost k A * B^(k-1)

def placedRate (k A B : ℕ) := chainRate k A * B

structure JointReadout [NeZero N] [NeZero p] (k A L n : ℕ)
    (S : ι → Low p → ZMod N → ℂ) where
  dim : ℕ
  size : dim ≤ A*n^(k-1)
  model : Model dim
  step : model.step = k
  realized : model.Realized
  rationality : model.Rationality 1
  height : model.PresentationHeight 1
  integer : IntegerLaw model
  signed : SignedAxes model
  layers : profile model.w k A n
  first : Vec dim
  second : Vec dim
  third : Vec dim
  clocks : ClockTriple N p model first second third
  read : ι → Vec dim → ℂ
  decoder : ∀ i, model.Decoder 1 ((2:ℝ)^(L*n)) (read i)
  exactValue : ∀ i t z, read i (visit model first second third t z) = S i z t

theorem JointReadout.word_bound [NeZero N] [NeZero p] {S : ι → Low p → ZMod N → ℂ}
    (J : JointReadout k A L n S) (i : ι) (x y : Vec J.dim) :
    ‖J.read i x - J.read i y‖ ≤ (2:ℝ)^(L*n) * J.model.wordDist x y :=
  ((J.decoder i).2 x y).trans
    (mul_le_mul_of_nonneg_left (J.model.compare_word x y).1 (by positivity))

#print axioms profile.enlarge
#print axioms profile.scale_back
#print axioms JointReadout.word_bound

end Cyclic.Orders.Joint.ArrayLift
end
