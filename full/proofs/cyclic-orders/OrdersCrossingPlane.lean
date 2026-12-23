import OrdersCrossingEighth
import OrdersArityForward

/-! Use the full pair of translation and frequency
as the row index. This allows several frequencies in every
translation fibre, with arbitrary weights. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p : ℕ} [NeZero p] (f : ZMod p → ℂ)


abbrev Plane (p : ℕ) := ZMod p × ZMod p

def waveRow (t : Plane p) (x : ZMod p) :=
  f (x+t.1) * conj (chi t.2 x)

def pairing (t v : Plane p) :=
  chi t.2 v.1 * conj (chi t.1 v.2)

def auxiliary (t z : Plane p) :=
  conj (chi t.2 (z.2-t.1)) * f (z.1+t.1) * conj (f (z.2-(z.1+t.1)))

def ambiguity (t : Plane p) := ‖hat (clockDiff f t.1) t.2‖^2

lemma row_frequency (t : Plane p) :
    (𝔼 x, waveRow f t x * conj (f x)) = hat (clockDiff f t.1) t.2 := by
  refine expect_congr rfl fun x _ => ?_
  unfold clockDiff waveRow
  ring

lemma auxiliary_bound (hf : Bdd f) (t z : Plane p) : ‖auxiliary f t z‖ ≤ 1 := by
  rw [auxiliary,norm_mul,norm_mul,Complex.norm_conj,norm_chi,one_mul,Complex.norm_conj]
  exact mul_le_one₀ (hf _) (norm_nonneg _) (hf _)

lemma pairing_norm (t v : Plane p) : ‖pairing t v‖ = 1 := by
  rw [pairing,norm_mul,Complex.norm_conj,norm_chi,norm_chi,one_mul]

lemma pairing_diff (t s v : Plane p) :
    pairing t v * conj (pairing s v) = pairing (t-s) v := by
  simp only [pairing,Prod.fst_sub,Prod.snd_sub,chi,← AddChar.map_neg_eq_conj,
    ← AddChar.map_add_eq_mul]
  congr 1
  ring

#print axioms row_frequency
#print axioms auxiliary_bound
#print axioms pairing_norm
#print axioms pairing_diff

end Cyclic.Orders.Joint.Crossing
end
