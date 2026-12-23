import OrdersRelayColumns

/-! Unpack a single signed word at each coordinate.
Repetitions or algebraic dependencies among scalar generators are
unrestricted. -/
noncomputable section
namespace Cyclic.Orders.Joint.Relay
open Finset
open Denom.Exact (IBox ev)
open NearFour (Vec Regular)
open NearFour.Exact.Spectral (boxBalls)
open NearFour.Three (Small)
open Menu (eval)
open Walks (Palette)
open Stencil (boxes)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n b d e r l m k t : ℕ} [NeZero m] {W : Vec d}


lemma decode {x : Vec r} (h : IBox n (data r W) x) (i : Fin r) : IBox n W (x i) := by
  obtain ⟨u,hu,rfl⟩ := h
  let σ := Fintype.equivFin (Sides r d)
  let f : Sides r d → ℤ := u ∘ σ
  have he : ev (data r W) u = eval (columns r W) f := by
    have hx : f ∘ σ.symm = u := funext fun j => congrArg u (σ.apply_symm_apply j)
    exact (congrArg (ev (data r W)) hx.symm).trans
      (σ.symm.sum_comp (fun v => f v • columns r W v))
  rw [he,entries]
  exact ⟨_,fun j => hu (σ (i,j)),rfl⟩

lemma push {V : Type} [AddCommGroup V] {P : Fin d → V} {x : V}
    (a : V →+ ℝ) (h : (boxBalls e P).near t x) : (boxBalls e (a ∘ P)).near t (a x) := by
  obtain ⟨z,hz,rfl⟩ := h
  exact ⟨z,hz,by simp only [ev,map_sum,map_zsmul,Function.comp_apply]⟩

omit [NeZero m] in
lemma push_palette {f : ZMod m → Vec r} (a : Vec r →+ ℝ)
    (h : Palette n (boxes r e W) f) :
    Palette n (boxBalls e (a ∘ data r W)) (a ∘ f) := by
  obtain ⟨P,hP⟩ := h
  refine ⟨a ∘ P,?_⟩
  intro x y
  obtain ⟨i,hi⟩ := hP x y
  exact ⟨i,by simpa only [Function.comp_apply,map_add,map_sub] using push a (encode _ hi)⟩

#print axioms decode
#print axioms push_palette
end Cyclic.Orders.Joint.Relay
end
