import OrdersArrayLiftConjugationReturn
import OrdersCoordDecoder

/-! Right multiplication by a correcting integer family
changes no cosets. After conjugating the live element,
one bounded left translation suffices at each sample. -/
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


def correction (G : Model d) (X I : Sample m → Vec d) (z : Sample m) :=
  G.mul (X z) (I z)

theorem read_conjugate (h : Closed G m) (hi : Filtered G.w 0 I)
    (X : Sample m → Vec d) (z : Sample m) (x : Vec d) :
    readSite G m h (correction G X I z) z (conjugateMap h hi x) =
      G.mul (G.mul (X z) x) (I z) := by
  unfold readSite
  rw [project_conjugate]
  unfold correction twisted
  rw [G.assoc,G.mul_inv_cancel,G.assoc]

theorem recover_left (h : Closed G m) (hi : Filtered G.w 0 I) (hz : IntegerFamily I)
    (X : Sample m → Vec d) (hs : Nil.integral z) (x : Vec d) :
    G.EquivMod (G.mul (X z) x)
      (readSite G m h (correction G X I z) z (conjugateMap h hi x)) := by
  rw [read_conjugate]
  exact G.equiv_mul (hz.at_site hs) _

theorem recover_disk (h : Closed G m) (hi : Filtered G.w 0 I) (hz : IntegerFamily I)
    (X : Sample m → Vec d) (hs : Nil.integral z) {F : Vec d → ℂ} (hf : G.Invariant F)
    (x : Vec d) :
    F (readSite G m h (correction G X I z) z (conjugateMap h hi x)) = F (G.mul (X z) x) :=
  (hf.eq (recover_left h hi hz X hs x)).symm

#print axioms read_conjugate
#print axioms recover_left
#print axioms recover_disk

end Cyclic.Orders.Joint.ArrayLift
end
