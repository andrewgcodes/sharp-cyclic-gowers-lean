import OrdersAritySparseGain
import OrdersReturnFlagCorner

/-! Use forward differences in the distinguished
clock direction. This keeps the signs in the squared
Fourier identity unchanged for every parity. -/
noncomputable section
namespace Cyclic.Orders.Joint.Arity
open Gowers Finset
open Cyclic.Orders.Flag (X avg der corner Word)
open Cyclic.Orders.Flag.Removal (phaseDiff)
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r : ℕ} [NeZero p] {f : ZMod p → ℂ}


def clockDiff (f : ZMod p → ℂ) (u x : ZMod p) := conj (f x) * f (x+u)

omit [NeZero p] in
lemma clockDiff_bdd (hf : Bdd f) (u : ZMod p) : Bdd (clockDiff f u) := by
  intro x
  rw [clockDiff,norm_mul,Complex.norm_conj]
  exact mul_le_one₀ (hf x) (norm_nonneg _) (hf _)

lemma clockDiff_avg (f : ZMod p → ℂ) (u : ZMod p) (h : X p r) :
    avg (clockDiff f u) h = avg f (Fin.cons u h : X p (r+1)) := by
  rw [Flag.BoxSmooth.avg_cons,avg,autocorr]
  refine expect_congr rfl fun x _ => ?_
  have he (w : Word r) : vertex h x w + u = vertex h (x+u) w := by
    unfold vertex
    abel
  simp only [der,corner,clockDiff,he,twist_mul,twist_conj,prod_mul_distrib,map_prod]

def omitFactors (B : Fin r → X p r → ZMod p → ℂ) :=
  (∀ i h, Bdd (B i h)) ∧ ∀ i h x, B i (Function.update h i x) = B i h

def withFactors (V : X p r → ZMod p → ℂ) (B : Fin r → X p r → ZMod p → ℂ)
    (h : X p r) (u : ZMod p) :=
  V h u * ∏ i, B i h u

def endpoint (V : X p r → ZMod p → ℂ) (b u : ZMod p) (h : X p r) :=
  paired (V h) (b+u) b

omit [NeZero p] in
lemma endpoint_product (V : X p r → ZMod p → ℂ) (B : Fin r → X p r → ZMod p → ℂ)
    (b u : ZMod p) (h : X p r) :
    endpoint (withFactors V B) b u h =
      endpoint V b u h * ∏ i, endpoint (B i) b u h := by
  simp only [endpoint,withFactors,paired,map_mul,map_prod,prod_mul_distrib]
  ring

#print axioms clockDiff_bdd
#print axioms clockDiff_avg
#print axioms endpoint_product

end Cyclic.Orders.Joint.Arity
end
