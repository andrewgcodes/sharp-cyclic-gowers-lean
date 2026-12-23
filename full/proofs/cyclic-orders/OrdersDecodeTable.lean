import OrdersDecodeForm

/-! Read out the two ordinary terms together as one
bi-affine main term and one list of bi-affine residues. -/
noncomputable section
namespace Cyclic.Orders.Joint.Decode
open Finset
open NearFour (Vec Lifts BiAffine)
open NearFour.Slope (Y read Gap)
open NearFour.Metric (Close)
open Drift (Space step real project)
open NearFour.ShortGrid (Coeff)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d p m n b c r s : ℕ} {U : Vec d} {W : Submodule ℝ (Vec d)} {R B : ℝ}
open NearFour.PairProof (join_lifts)
open Cyclic.Orders.Joint.Scale (Term Decomposition)
variable {z v h j : ℕ} {x u : ZMod p → Coeff r} {P : ZMod p × ZMod p → Prop}
    {f : ZMod p → ZMod p → ℝ}
    [NeZero p] (T : Decomposition (step U W) (project U W) x u P
      (fun s t => real U W (f s t)) v b c h z)

def body (s t : ZMod p) := T.s • T.left.form x s t + T.t • T.right.form x t s

def form (D : Vec r →ₗ[ℝ] Vec r) (L : Y d →ₗ[ℝ] ℝ) :=
  merge (axis T.left D T.s L) (axis T.right D T.t L)

theorem form_eval (D : Vec r →ₗ[ℝ] Vec r) (L : Y d →ₗ[ℝ] ℝ)
    (X : ZMod p → Vec r) (hx : ∀ s i, (x s i:ℝ) = D (X s) i)
    (s t : ZMod p) :
    (form T D L).eval (Fin.append (T.left.Z s) (X s)) (Fin.append (T.right.Z t) (X t)) =
      L (body T s t) := by
  rw [form,merge_eval,axis_eval _ _ _ _ X x hx,axis_eval _ _ _ _ X x hx,body,map_add]

theorem scalar (D : Vec r →ₗ[ℝ] Vec r)
    (X : ZMod p → Vec r) (hX : Lifts n X) (hx : ∀ s i, (x s i:ℝ) = D (X s) i)
    (hW : Gap U W R) (hR : 2^z + d*R + 1 ≤ 2^j) :
    ∃ (r' s' : ℕ) (X' : ZMod p → Vec r') (Y' : ZMod p → Vec s'),
    ∃ (Q : BiAffine r' s') (Q' : Fin d → BiAffine r' s') (g : Coeff r → Coeff r → ℝ),
      Lifts (b+n) X' ∧ Lifts (c+n) Y' ∧ ∀ s t, T.E (s,t) →
        ∃ e : Vec d, (∀ i, |e i| ≤ (2:ℝ)^j) ∧
          (∀ i, ∃ w : ℤ, e i - (Q' i).eval (X' s) (Y' t) = w) ∧
          T.D • f s t = Q.eval (X' s) (Y' t) + (∑ i, U i * e i) + g (u s) (u t) := by
  choose lift hl using (fun a b => QuotientAddGroup.mk'_surjective (Drift.relations U W)
    (T.g a b))
  let L : Y d →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ (Vec d)
  let M := fun i => -((LinearMap.proj i).comp (LinearMap.snd ℝ ℝ (Vec d)))
  refine ⟨_,_,_,_,form T D L,fun i => form T D (M i),fun a b => value U (lift a b),
    join_lifts T.left.lifts hX,join_lifts T.right.lifts hX,?_⟩
  intro s t hs
  have he : Close (step U W) (2^z) (real U W (T.D • f s t) -
      (project U W (body T s t) + project U W (lift (u s) (u t)))) := by
    rw [map_nsmul,show project U W (lift (u s) (u t)) = T.g (u s) (u t) from hl _ _]
    exact T.close s t hs
  obtain ⟨e,hb,ha,h⟩ := restore hW he
  refine ⟨e,fun i => (show |e i| ≤ ‖e‖ from norm_le_pi_norm e i).trans (hb.trans hR),?_,?_⟩
  · intro i
    rw [form_eval T D _ X hx]
    exact ha i
  rw [form_eval T D _ X hx]
  exact h

#print axioms scalar
end Cyclic.Orders.Joint.Decode
end
