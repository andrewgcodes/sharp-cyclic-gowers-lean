import OrdersArrayLiftLive

/-! Use the joint degree as a grading for substitution
in the original model. Hence any fixed sample family can
act on a live polynomial without increasing total degree. -/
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


def JointPoly (k : ℕ) (f : ℤ × Sample m → ℝ) :=
  ∃ P : Series m, JointDegree k P ∧ ∀ t : ℤ × Sample m, eval t.2 (P t.1) = f t

def jointGrading (m : ℕ) : Nil.Grading (ℤ × Sample m) where
  deg := JointPoly
  const c := ⟨fun _ => C c,JointDegree.fixed (by simp),fun t => by rw [eval_C]⟩
  mono := by
    rintro k l f h ⟨P,hp,he⟩
    exact ⟨P,hp.mono h,he⟩
  add := by
    rintro k f g ⟨P,hp,he⟩ ⟨Q,hq,he'⟩
    exact ⟨_,hp.add hq,fun t => by rw [map_add,he t,he' t]⟩
  mul := by
    rintro k l f g ⟨P,hp,he⟩ ⟨Q,hq,he'⟩
    exact ⟨_,hp.mul hq,fun t => by rw [map_mul,he t,he' t]⟩

def JointFamily (w : Fin d → ℕ) (X : ℤ × Sample m → Vec d) :=
  ∀ a, JointPoly (w a) (fun t => X t a)

lemma fixed_family {B : Sample m → Vec d} (h : Filtered w 0 B) :
    JointFamily w (fun t : ℤ × Sample m => B t.2) := by
  intro a
  obtain ⟨P,hp,he⟩ := h a
  have hd : P.totalDegree ≤ w a := by
    rcases hp with rfl|h₀
    · simp
    · omega
  exact ⟨_,JointDegree.fixed hd,fun t => he t.2⟩

lemma joint_mul (G : Model d) {X Y : ℤ × Sample m → Vec d}
    (hx : JointFamily G.w X) (hy : JointFamily G.w Y) :
    JointFamily G.w (fun t => G.mul (X t) (Y t)) :=
  Nil.PolynomialOps.prod (jointGrading m) (G:=G) (p:=X) (q:=Y) hx hy

lemma joint_slice {X : ℤ × Sample m → Vec d} (hx : JointFamily w X) (x : ℤ) :
    Filtered w 0 (fun z => X (x,z)) := by
  intro a
  obtain ⟨P,hp,he⟩ := hx a
  exact ⟨P x,Or.inr (by simpa only [Nat.add_zero] using hp.1 x),fun z => he (x,z)⟩

#print axioms fixed_family
#print axioms joint_mul
#print axioms joint_slice

end Cyclic.Orders.Joint.ArrayLift
end
