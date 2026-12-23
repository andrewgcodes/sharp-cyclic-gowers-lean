import OrdersPrivateServe

/-! At a fixed first label the horizontal-zero line words have
polynomial integral second coordinates. Their carrier has no
factor for the number of possible first labels. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open Denom.Exact (IBox)
open Cyclic.Orders.Joint.Dilation (Seed mult Covers)
namespace Plane
variable {V : Type} [AddCommGroup V] [Module ℝ V] {p r s d n m b : ℕ}
  [Fact (Nat.Prime p)] {A : ZMod p × ZMod p → Prop} {q : ZMod p → ZMod p → V}

def rightLine (X : Option (Fin r) → ℝ) (s : ℕ) :
    NearFour.Vec (Fintype.card (Option (Fin s))) →ₗ[ℝ] (Index r s → ℝ) where
  toFun y := times X (y ∘ Fintype.equivFin _)
  map_add' y z := by ext;simp [times,mul_add]
  map_smul' c y := by ext;simp [times]; ring

def Lines (A : ZMod p × ZMod p → Prop) (q : ZMod p → ZMod p → V)
    (a : ZMod p) (b : ℕ) (U : Fin m → V) (L : ℕ) :=
  ∀ {J : Type} [Fintype J] (x : J → ZMod p) (w : J → ℤ),
    cost w ≤ 2^b → (∑ j, w j = 0) → eval x w = 0 →
    ∀ v : ZMod p, (∀ j, w j ≠ 0 → A (a,x j+v)) →
    IBox L U (eval (fun j => q a (x j+v)) w)

theorem lines (M : Plane p r s d n A q) (a : ZMod p) (B K : ℕ)
    (hK : 2 ≤ K) (hB : b+2*n ≤ B*K)
    (hr : (B+6)*(s+1+(d+d)) + 1 ≤ (2^K)^3) :
    ∃ l ≤ (B+6)*(s+1+(d+d)), ∃ U : Fin l → V, Lines A q a b U (8*K) := by
  let e := Fintype.equivFin (Option (Fin s))
  obtain ⟨l,hl,U,H⟩ := M.line_box (rightLine (aug (M.Z a)) s) B K hK hB
    (by simpa only [Fintype.card_option,Fintype.card_fin] using hr)
  refine ⟨l,by simpa only [Fintype.card_option,Fintype.card_fin] using hl,U,?_⟩
  intro J _ x w hw hw' hx v ha
  let Y := shifted M.Y v ∘ x
  have hy : Bounded (b+2*n) (eval Y w) :=
    (eval_bounded (fun j _ => shifted_bound M.hy v (x j)) hw).mono (by omega)
  have hi : Integral (eval Y w) := shifted_digits M.hy v x w hw' hx
  apply H (fun j => (a,x j+v)) w hw ha (eval Y w ∘ e.symm)
    (fun i => hy (e.symm i)) (fun i => hi (e.symm i))
  have hh : (eval Y w ∘ e.symm) ∘ e = eval Y w := by funext i; simp
  change eval (fun j => times (aug (M.Z a)) (Y j)) w =
    times (aug (M.Z a)) ((eval Y w ∘ e.symm) ∘ e)
  rw [hh,right_sum]

#print axioms lines
end Plane
end Cyclic.Orders.Joint.Menu
end
