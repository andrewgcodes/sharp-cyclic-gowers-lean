import OrdersArrayLiftRecovery

/-! Measure elementary left moves by actual word paths
before taking the quotient. A swap with a noncommuting
letter introduces a single strictly heavier letter. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
open Nil (axis cut)
variable {G : Model d} {b : Vec d} {R : ℝ}


def Within (G : Model d) (x y : Vec d) (L : ℝ) : Prop :=
  ∃ r, G.Chain Model.isAxis x y r ∧ r ≤ L

variable {x y z : Vec d} {L M : ℝ}

lemma Within.refl (x : Vec d) (h : 0 ≤ L) : Within G x x L := ⟨0,.refl _,h⟩

lemma Within.mono (h : Within G x y L) (hl : L ≤ M) : Within G x y M := by
  obtain ⟨r,hr,hle⟩ := h
  exact ⟨r,hr,hle.trans hl⟩

lemma Within.append (h : Within G x y L) (h' : Within G y z M) :
    Within G x z (L + M) := by
  obtain ⟨r,hr,hle⟩ := h
  obtain ⟨t,ht,hte⟩ := h'
  exact ⟨_,hr.append ht,add_le_add hle hte⟩

lemma Within.axis_step (x : Vec d) (a : Fin d) (t : ℝ) :
    Within G x (G.mul (axis a t) x) |t| :=
  ⟨_,Model.Chain.single G x ⟨a,t,rfl⟩,(Nil.norm_axis _ _).le⟩

lemma signed_change (hs : SignedAxes G) (a c : Fin d) (s t : ℝ) :
    G.comm (axis a s) (axis c t) = 0 ∨
    ∃ (e : Fin d) (u : ℝ), G.w c < G.w e ∧ |u| = |s| * |t| ∧
      G.comm (axis a s) (axis c t) = axis e u := by
  rcases hs a c with hz|⟨e,he⟩
  · exact Or.inl (hz s t)
  have hn : G.comm (axis a 1) (axis c 1) e ≠ 0 := by
    rcases he with h|h <;> rw [h,Nil.axis_self] <;> norm_num
  have hw := comm_weight G hn
  have hp := G.positive a
  right
  rcases he with h|h
  · exact ⟨e,s*t,by omega,abs_mul _ _,h s t⟩
  exact ⟨e,-(s*t),by omega,by rw [abs_neg,abs_mul],h s t⟩

#print axioms Within.append
#print axioms Within.axis_step
#print axioms signed_change

end Cyclic.Orders.Joint.ArrayLift
end
