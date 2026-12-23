import OrdersRectExactFourLocal
import OrdersRectExactFourHalve
import OrdersDenomExactFourThin

/-! Read all coefficient functionals simultaneously. The agreement
subset is chosen on the label axis before the right fibres are thinned. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Axis
open Finset
open Sharp (eps)
open Cube (pr)
open scoped Classical
set_option autoImplicit false
variable {p r s d n m t A C : ℕ} {I : Type} {Z : ZMod p → Vec r} {Y : ZMod p → Vec s}

lemma join_lifts [NeZero p] (hZ : Lifts n Z) (hY : Lifts m Y) :
    Lifts (n+m) (extend Z Y) := by
  refine ⟨Nat.add_le_add hZ.size hY.size,?_,?_,?_⟩
  · intro x i
    cases i using Fin.addCases with
    | left i =>
      rw [extend,Fin.append_left]
      exact (hZ.bound _ _).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))
    | right i =>
      rw [extend,Fin.append_right]
      exact (hY.bound _ _).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))
  · intro i
    cases i using Fin.addCases with
    | left i => simpa only [extend,Fin.append_left] using hZ.character i
    | right i => simpa only [extend,Fin.append_right] using hY.character i
  intro _
  apply GraphLift.ordered_regular.mpr
  refine Ordered.Regular.combine (GraphLift.ordered_regular.mp hZ.regular)
    (GraphLift.ordered_regular.mp hY.regular) le_rfl Fin.append ?_
  intro a b c e
  funext i
  cases i using Fin.addCases <;> simp

theorem readout (A : ℕ) (hA : 1 ≤ A) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ n : ℕ, 2 ≤ n → ∀ {p r s : ℕ} [Fact (Nat.Prime p)]
    {I : Type} {Z : ZMod p → Vec r} {S : ZMod p → Prop}
    (Y : ZMod p → Vec s) (c : ZMod p → I → Functional s),
    Lifts (A*n) Z → eps (A*n) ≤ pr S → Freiman S c →
    ∃ (r' : ℕ) (Z' : ZMod p → Vec r') (E : ZMod p → Prop) (U : I → BiAffine r' s),
      Refines Z Z' ∧ Lifts (K*n) Z' ∧ (∀ a, E a → S a) ∧ eps (K*n) ≤ pr E ∧
      ∀ a, E a → ∀ x i, value Z' Y U a x i = c a i (Y x) := by
  obtain ⟨k,hk,h⟩ := graph_lifts A hA
  refine ⟨A+k,by omega,?_⟩
  intro n hn p r s _ I Z S Y c hz hs hfree
  obtain ⟨E,hE,he,d,W,M,v,hW,hw⟩ := h n hn S c hs hfree
  let U := fun i => pull (axisReadout M v i) (snd r d) LinearMap.id
  refine ⟨r+d,extend Z W,E,U,refines_append _ _,?_,hE,
    (eps_le (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))).trans he,?_⟩
  · rw [add_mul]; exact join_lifts hz hW
  · intro a ha x i
    unfold U value
    rw [eval_pull,extend,snd_append,LinearMap.id_apply,
      axisReadout_eval,←hw a ha]

variable [NeZero p]

lemma restrict_domain {E : ZMod p → Prop} {D : Domain p} (hE : eps n ≤ pr E)
    (h : ∀ a, E a → fullRows m D a) (hY : Lifts t Y) :
    ∃ D' : Domain p, (∀ v, D' v → D v) ∧ (∀ a, L D' a → E a) ∧
      eps (n+m+(2*t+4)) ≤ pr D' ∧ Freiman (R D') Y := by
  have hd : eps (n+m) ≤ pr (fun v : ZMod p × ZMod p => E v.1 ∧ D v) := by
    rw [Ordered.eps_add']
    refine (mul_le_mul_of_nonneg_right hE (eps_pos _).le).trans
      (Cube.pr_partial E (fun a x => E a ∧ D (a,x)) ?_)
    intro i hi
    exact (h i hi).trans (Cube.pr_mono fun _ hv => ⟨hi,hv⟩)
  obtain ⟨f,hf⟩ := freiman_color hY
  obtain ⟨j,hj⟩ := Ordered.freeze_tag (j := 2*t+4) (fun v : ZMod p × ZMod p => f v.2) hd
  refine ⟨_,fun _ h => h.2.2,?_,hj,?_⟩
  · rintro _ ⟨x,hx⟩
    exact hx.2.1
  · rintro x y z w ⟨_,hx⟩ ⟨_,hy⟩ ⟨_,hz⟩ ⟨_,hw⟩
    exact hf j x y z w hx.1 hy.1 hz.1 hw.1

#print axioms readout
#print axioms restrict_domain
end Cyclic.Orders.NearFour.Exact.Axis
end
