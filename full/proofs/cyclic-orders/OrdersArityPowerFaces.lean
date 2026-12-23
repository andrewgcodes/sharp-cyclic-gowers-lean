import OrdersAritySignedClean

/-! A tuple-dependent multiplier contracts the
Fourier mass. Raising a bounded factor to the chosen power
and dividing its clock argument preserves every omission. -/
noncomputable section
namespace Cyclic.Orders.Joint.Arity
open Gowers Finset
open Cyclic.Orders.Flag (X avg der corner Word)
open Cyclic.Orders.Flag.Removal (phaseDiff)
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r : ℕ} [Fact (Nat.Prime p)] {f : ZMod p → ℂ}
variable {d : ℕ} {η : ℝ}
variable {n m : ℕ} {F : ZMod p → ℝ} {E : X p (d+1) → Prop}
    {ξ : X p (d+1) → ZMod p}
variable {j : ℕ} {B : Fin r → X p r → ZMod p → ℂ} {w : X p r → ℂ}


def decorated (w : X p r → ℂ) (V : X p r → ZMod p → ℂ)
    (B : Fin r → X p r → ZMod p → ℂ) (v : X p r) (t : ZMod p) :=
  w v * withFactors V B v t

def raiseFaces (j : ℕ) (B : Fin r → X p r → ZMod p → ℂ) (i : Fin r) (v : X p r) :=
  powered j (B i v)

omit [Fact (Nat.Prime p)] in
lemma decorated_bdd (V : X p r → ZMod p → ℂ) (hv : ∀ v, Bdd (V v))
    (hw : Bdd w) (hb : omitFactors B) (v : X p r) :
    Bdd (decorated w V B v) := by
  intro t
  rw [decorated,withFactors,norm_mul,norm_mul,norm_prod]
  have hp := prod_le_one (s:=univ) (f:=fun i => ‖B i v t‖)
    (fun _ _ => norm_nonneg _) (fun i _ => hb.1 i v t)
  exact mul_le_one₀ (hw v) (by positivity) (mul_le_one₀ (hv v t) (by positivity) hp)

lemma raise_omit (hb : omitFactors B) (j : ℕ) : omitFactors (raiseFaces j B) := by
  constructor
  · intro i v t
    rw [raiseFaces,powered,norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hb.1 i v _)
  intro i v a
  rw [raiseFaces,raiseFaces,hb.2]

lemma decorated_power (V : X p r → ZMod p → ℂ) (w : X p r → ℂ)
    (B : Fin r → X p r → ZMod p → ℂ) (v : X p r) (j : ℕ) :
    powered j (decorated w V B v) = fun t =>
      w v^j * withFactors (fun h => powered j (V h)) (raiseFaces j B) v t := by
  funext t
  simp only [powered,decorated,withFactors,raiseFaces,mul_pow,← prod_pow]

lemma contract_mass (f V : ZMod p → ℂ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    sharedMass f (fun x => z*V x) ≤ sharedMass f V := by
  apply sum_le_sum
  intro a _
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sq_nonneg _)
  simp only [hat,mul_assoc,← mul_expect,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hz

#print axioms decorated_bdd
#print axioms raise_omit
#print axioms decorated_power
#print axioms contract_mass

end Cyclic.Orders.Joint.Arity
end
