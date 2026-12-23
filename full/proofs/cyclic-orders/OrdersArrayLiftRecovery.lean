import OrdersArrayLiftCurve

/-! At all integer sites the same polynomial curve
recovers the original sample cosets, allowing a bounded
left translation that depends only on the site. -/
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
variable (G : Model d)


theorem recover (h : Closed G m) (hx : JointFamily G.w X) :
    ∃ (B : Sample m → Vec d) (g : ℤ → Vec (dim G m)),
      (∀ a, Small (G.w a) (fun z => B z a)) ∧ (raw G m h).model.Curve g ∧
      ∀ (x : ℤ) z, Nil.integral z →
        G.EquivMod (X (x,z)) (G.mul (B z) (projectAt G m h z (g x))) := by
  obtain ⟨B,Y,hb,hy,hz,he⟩ := centered_form G hx
  refine ⟨B,lifted G h hy hz,hb,lifted_curve G h hy hz,?_⟩
  intro x z hzi
  rw [project_lifted]
  exact he x z hzi

theorem realized_curve (h : IntegerLaw G) (hs : SignedAxes G) (hx : JointFamily G.w X) :
    let H := (raw G m (closed_of_integer G h m)).model
    H.Realized ∧ H.Rationality 1 ∧ H.PresentationHeight 1 ∧
    ∃ (B : Sample m → Vec d) (g : ℤ → Vec (dim G m)),
      (∀ a, Small (G.w a) (fun z => B z a)) ∧ H.Curve g ∧
      ∀ (x : ℤ) z, Nil.integral z →
        G.EquivMod (X (x,z)) (G.mul (B z) (projectAt G m (closed_of_integer G h m) z (g x))) := by
  obtain ⟨hr,hp⟩ := model_heights G m (closed_of_integer G h m) hs
  exact ⟨model_realized G m h hs,hr,hp,recover G (closed_of_integer G h m) hx⟩

#print axioms recover
#print axioms realized_curve

end Cyclic.Orders.Joint.ArrayLift
end
