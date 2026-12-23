import OrdersBracketVertical
import OrdersControlMultiLift
import OrdersMomentsCircle

/-! Based lifts on the integer lattice, including real scalar
representatives whose high differences are integral. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Vertical
open Nil Finset
open scoped Classical
set_option autoImplicit false
variable {a b d s p k m D : ℕ}

variable {G : Model d} {r : Domain p a b → Vec d}
  {L : ℕ} {v : Domain p a b → ℝ}

lemma reduce_multiple (M : ℕ) (n : Fin b → ℤ) :
    (fun i => ((M • n) i : ZMod M)) = 0 := by
  funext i
  rw [Pi.smul_apply,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul]
  rfl

theorem lift_based (hr : G.Polynomial r) (hr₀ : r 0 = 0) :
    ∃ g : (Fin b → ℤ) → Vec d,
      (∀ x n, G.Curve (fun t : ℤ => g (x + t • n))) ∧
      (∀ j x h, G.Cube (a := j) (fun w => g (affine x h w))) ∧
      (∀ n, G.EquivMod (g n) (r (fun i => (n i : ZMod (p^a))))) ∧
      g 0 = 0 ∧ (∀ n, integral (g ((p^a : ℕ) • n))) := by
  obtain ⟨g,hg,hc,he⟩ := lift_orbit hr
  have h₀ : integral (G.inv (g 0)) := by
    have h : G.EquivMod (g 0) 0 := by
      have hz : (fun i => ((0 : Fin b → ℤ) i : ZMod (p^a))) = 0 := by ext; simp
      simpa only [hz,hr₀] using he 0
    simpa only [Model.EquivMod,G.mul_zero] using h
  let q := fun n => G.mul (g n) (G.inv (g 0))
  have hq (n) : G.EquivMod (q n) (r (fun i => (n i : ZMod (p^a)))) :=
    (G.equiv_mul h₀ _).symm.trans (he n)
  refine ⟨q,fun x n => (hg x n).mul (G.curve_const _),
    fun j x h => (hc j x h).mul (Model.Cube.const G _),hq,G.mul_inv _,?_⟩
  intro n
  have hi := (hq ((p^a : ℕ) • n)).symm
  rw [reduce_multiple,hr₀,Model.EquivMod,G.inv_zero,G.zero_mul] at hi
  exact hi

theorem lift_scalar (hs : 1 ≤ s)
    (hv : ∀ c : Params (s+1) (Domain p a b), ∃ j : ℤ, alt (fun u => v (slot u c)) = j) :
    ∃ l : (Fin b → ℤ) → ℝ,
      (∀ x n, curveGrading.deg s (fun t : ℤ => l (x+t • n))) ∧
      (∀ j x h, BoolPoly (a := j) s (fun w => l (affine x h w))) ∧
      (∀ n, ∃ z : ℤ, l n - (v (fun i => (n i : ZMod (p^a))) - v 0) = z) ∧
      (∀ n, ∃ z : ℤ, l ((p^a : ℕ) • n) = z) := by
  let f : Domain p a b → Vec 1 := fun x _ => v x - v 0
  have hf : (NP.line s hs).Polynomial f := by
    have ht := left_polynomial (NP.line_polynomial hs hv) (fun _ => -v 0)
    convert ht using 1
    funext x i
    change v x - v 0 = -v 0 + v x
    rw [sub_eq_add_neg,add_comm]
  obtain ⟨g,hg,hc,he,_,hi⟩ := lift_based hf (by funext i; exact sub_self _)
  refine ⟨fun n => g n 0,fun x n => hg x n 0,fun j x h => (hc j x h).boolPoly 0,
    fun n => ?_,fun n => hi n 0⟩
  obtain ⟨t,ht,het⟩ := Model.equiv_iff.mp (he n).symm
  obtain ⟨z,hz⟩ := ht 0
  have hh : v (fun i => (n i : ZMod (p^a))) - v 0 + t 0 = g n 0 :=
    congrFun het 0
  exact ⟨z,by dsimp only; rw [← hh,add_sub_cancel_left,hz]⟩

theorem lift_integral (hs : 1 ≤ s) (hv : IntegralLift (s+1) L v) :
    ∃ l : (Fin b → ℤ) → ℝ,
      (∀ x n, curveGrading.deg s (fun t : ℤ => l (x+t • n))) ∧
      (∀ j x h, BoolPoly (a := j) s (fun w => l (affine x h w))) ∧
      (∀ n, ∃ z : ℤ, l n - v (fun i => (n i : ZMod (p^a))) = z) ∧
      (∀ n, ∃ z : ℤ, l ((p^a : ℕ) • n) = z) := by
  simpa only [hv.2.1 (Nat.succ_pos s),sub_zero] using lift_scalar hs hv.2.2

#print axioms lift_based
#print axioms lift_scalar
#print axioms lift_integral
end Cyclic.Orders.Agreement.Vertical
end
