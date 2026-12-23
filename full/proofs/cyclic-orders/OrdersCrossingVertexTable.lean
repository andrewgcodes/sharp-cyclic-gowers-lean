import OrdersCrossingSharedMap

/-! The common orbit need only observe the two raw
evaluations of the public entry at each vertex. A tuple
of indices contributes no extra dimension. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
open Sharp (eps)
open Cyclic.Orders.Flag (X avg)
open NearFour (blockIndex)
variable {p r m J D n b : ℕ} {I : Type}
variable {P : X p (r+2) → I → ℂ} {s : History p} {g : X p (r+2) → ℂ}
open Arity
open Cyclic.Orders.Flag (Word)
open Cyclic.Orders.Flag.Removal (masked)
variable {K : Type} {Q : X p (r+2) → K → ℂ} [Fact (Nat.Prime p)]


def vertexTable (V : I → X p r → ZMod p → ℂ) (j : ℕ) (z : ZMod p) (c : X p r)
    (x : X p (r+1)) (a : Word r × I × Bool) :=
  V a.2.1 (masked c (Fin.tail x) a.1)
    ((j:ZMod p)⁻¹ * (if a.2.2 then z+x 0 else z))

variable {j l : ℕ} {z : ZMod p} {c : X p (r+1)}
    {V : I → X p (r+1) → ZMod p → ℂ}

lemma vertex_change (hv : ∀ i v, Bdd (V i v)) (hj : j ≤ 2^l)
    {x y : X p (r+2)} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i, ‖vertexTable V j z c x i - vertexTable V j z c y i‖ ≤ δ) (a : Word (r+1) → I) :
    ‖cornerList V j z c a x - cornerList V j z c a y‖ ≤ (2:ℝ)^(r+1+1+l)*δ := by
  have he : AtVertices V j z c δ x y := fun w i =>
    ⟨h (w,i,true),h (w,i,false)⟩
  have hm : (j:ℝ)*δ ≤ (2:ℝ)^l*δ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hδ
  refine (corner_change hv he a).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add hm hm)
    (by positivity : 0 ≤ (2:ℝ)^(r+1))).trans_eq ?_
  rw [pow_add _ _ l,pow_succ _ (r+1)]
  ring

theorem observe_vertices (hv : ∀ i v, Bdd (V i v)) (hj : j ≤ 2^l)
    (h : Shared (vertexTable V j z c) s m J D n) :
    Shared (fun v a => cornerList V j z c a v) s m J D (r+1+1+l+n) :=
  h.map (fun _ _ _ hδ hh => vertex_change hv hj hδ hh)

#print axioms vertex_change
#print axioms observe_vertices

end Cyclic.Orders.Joint.Crossing
end
