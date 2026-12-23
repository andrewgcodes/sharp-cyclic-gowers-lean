import OrdersStarCorrection

/-! All replicas use the same four indices. The residual in the
first position is read with one common code, and the second
ordinary word is integral by its horizontal and mass equations. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false


namespace Correction
variable {I H J : Type} [Fintype J] {p k D n m b : ℕ} [Fact (Nat.Prime p)]
  {S : J → ZMod p → Prop} {w : J → ℤ} {a a₀ : ZMod p} {T : ZMod p → Prop}
  (C : Correction S w a a₀ k T D)

def delta (Z : ZMod p → I → ℝ) (j₀ : J) (t v : ZMod p) :=
  eval Z (C.u t j₀).coeff - eval Z (C.u v j₀).coeff

omit [Fintype J] in
lemma delta_reads (j₀ : J) {Z : ZMod p → I → ℝ} {α : I → ZMod p} (hZ : RegularLift Z α)
    (t v : ZMod p) : Reads α (C.delta Z j₀ t v) (t-v) := by
  have h (i) : Reads α (eval Z (C.u i j₀).coeff) i := by
    have h' := hZ.word _ (C.u i j₀).zero id
    rw [(C.u i j₀).displacement,Function.comp_id] at h'
    exact h'
  exact (h t).sub (h v)

omit [Fintype J] in
lemma delta_bound (j₀ : J) {Z : ZMod p → I → ℝ} (hZ : ∀ z, Bounded n (Z z))
    (t v : ZMod p) : Bounded (k+n+1) (C.delta Z j₀ t v) :=
  (eval_bounded (fun z _ => hZ z) (C.u t j₀).bound).sub
    (eval_bounded (fun z _ => hZ z) (C.u v j₀).bound)

omit [Fintype J] in
lemma initial_reads (j₀ : J) {Z : ZMod p → I → ℝ} {α : I → ZMod p} (hZ : RegularLift Z α) :
    Reads α (Z a - Z a₀ - C.delta Z j₀ C.i C.j) (D * (C.l-C.m)) := by
  have hx := hZ.word _ (step_zero a a₀) id
  rw [Function.comp_id,eval_step,eval_step,id_eq,id_eq,C.eq] at hx
  have h := hx.sub (C.delta_reads j₀ hZ C.i C.j)
  rwa [add_sub_cancel_left] at h

theorem travel (j₀ : J) (Z : ZMod p → I → ℝ) (Y : J → H → ℝ)
    (h : ∀ t v, T t → T v → Aligned C.u Z j₀ t v) :
    let F := fun z : J × ZMod p => times (Z z.2) (Y z.1)
    eval F C.first = times (Z a - Z a₀ - C.delta Z j₀ C.i C.j) (eval Y w) ∧
    eval F C.second = times (C.delta Z j₀ C.l C.m) (-eval Y w) := by
  let F := fun z : J × ZMod p => times (Z z.2) (Y z.1)
  have ht (t v) (h₁ : T t) (h₂ : T v) :
      eval F (moves C.u w t) - eval F (moves C.u w v) = times (C.delta Z j₀ t v) (eval Y w) :=
    diff_tensor Z Y w (fun j => (C.u t j).coeff) (fun j => (C.u v j).coeff)
      (fun j _ => h _ _ h₁ h₂ j)
  have he : eval F (rect w a a₀) = times (Z a - Z a₀) (eval Y w) :=
    grid_tensor Z Y w (fun _ => step a a₀) (fun _ _ => eval_step Z a a₀)
  constructor
  · change eval F C.first = _
    rw [first,eval_diff,eval_diff,he,ht _ _ C.hi C.hj]
    exact (map_sub (leftMul (eval Y w)) _ _).symm
  change eval F C.second = _
  rw [second,eval_diff,← neg_sub,ht _ _ C.hl C.hm]
  exact (map_neg (rightMul _) _).symm

#print axioms initial_reads
#print axioms travel
end Correction
end Cyclic.Orders.Joint.Menu
end
