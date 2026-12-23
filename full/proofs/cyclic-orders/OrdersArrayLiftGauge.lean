import OrdersArrayLiftDrop

/-! One bounded family of left translations works for
every live argument. For every integer sample it recovers
the original coset from the normalized joint polynomial. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
open Nil (curveGrading)
open Finsupp (degree)
variable {l : ℕ}
variable {X : ℤ × Sample m → Vec d}


theorem centered_form (G : Model d) (hx : JointFamily G.w X) :
    ∃ (B : Sample m → Vec d) (Y : ℤ × Sample m → Vec d),
      (∀ a, Small (G.w a) (fun z => B z a)) ∧ JointFamily G.w Y ∧
      (∀ z, Y (0,z) = 0) ∧
      ∀ (x : ℤ) z, Nil.integral z → G.EquivMod (X (x,z)) (G.mul (B z) (Y (x,z))) := by
  obtain ⟨B,I,hb,hi,_,hs,hzero,he⟩ := normalized_origin G (joint_slice hx 0)
  let Y := fun t : ℤ × Sample m => normalize G B I (fun z => X (t.1,z)) t.2
  have hy : JointFamily G.w Y :=
    joint_mul G (fixed_family (filtered_inv G hb)) (joint_mul G hx (fixed_family hi))
  exact ⟨B,Y,hs,hy,hzero,fun x z hz => he (fun y => X (x,y)) z hz⟩

def pointAt (G : Model d) (hx : JointFamily G.w X) (hz : ∀ z, X (0,z) = 0)
    (x : ℤ) : sampleGroup G m :=
  ⟨fun z => G.ofVec (X (x,z)),sample_family hx hz x⟩

theorem pointAt_coordinate (G : Model d) (hx : JointFamily G.w X)
    (hz : ∀ z, X (0,z) = 0) (a : Fin d) :
    JointDegree (G.w a) (fun x => coordinate G (pointAt G hx hz x) a) := by
  obtain ⟨P,hp,he⟩ := hx a
  have hm : (fun x => coordinate G (pointAt G hx hz x) a) = P := by
    funext x
    exact coordinate_unique G _ _ _ fun z => he (x,z)
  rw [hm]
  exact hp

#print axioms centered_form
#print axioms pointAt_coordinate

end Cyclic.Orders.Joint.ArrayLift
end
