import OrdersPolarDiagonalTriple

/-! Charge both the number of displacement letters
and the opening error to the original input exponent. The
width of the coarse table enters only in the error. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Vec Lifts Freiman Separate)
open NearFour.Exact.Pivot (axis expansion)
open NearFour.Slope (Y read Quad alt4)
open TripleSlope (companion entry)
open Coord (integral)
open Denom.Exact (ev)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n r q a : ℕ} {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}
    (S : Sheet p)
open Reclose (Retraction enlarged insertTop)
open NearFour.Exact (Tracks)
open NearFour.Exact.Periods (dot)
open Polarize (letters opened external opening)
variable {S} {A B t m : ℕ} {K : ∀ j, Submodule ℝ (Vec (S.newWidth j))}
    {R : ∀ j, Retraction (K j)} {ω : Fin m → Vec (S.q+S.width)}
    {ξ : Point (ZMod p) → ZMod p}
open Tall (labelExp wordExp)
open Gowers
open Gowers.Glue (unit)
open Cyclic.Orders.Flag (phase der X)
open Polarize (active withClock diagonalCost transfer_triple)
variable [Tall.Scale] {C L : ℕ}


def measurementCost (A B C L : ℕ) :=
  2 + B + 2*Spectrum.cost 2*A + (2*C+L+1+3*labelExp) + (L+C)

lemma slot_log (ht : 2 ≤ t) (K : ℕ) :
    K*t^(3*labelExp) ≤ 2^((K+3*labelExp)*t^labelExp) := by
  have h₀ : 1 ≤ t^labelExp := Nat.one_le_pow _ _ (by omega)
  have h₁ : t ≤ t^labelExp := Nat.le_self_pow (by have := Tall.label_lower;omega) _
  rw [add_mul,pow_add 2,mul_comm (3*labelExp),pow_mul 2 (t^labelExp) (3*labelExp)]
  exact Nat.mul_le_mul ((Nat.lt_two_pow_self (n:=K)).le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ h₀)))
    (Nat.pow_le_pow_left (h₁.trans Nat.lt_two_pow_self.le) _)

lemma measurement_cost (A B : ℕ) {u v : ℕ} (ht : 2 ≤ t)
    (hu : u ≤ C*t^(2*labelExp+2)) (hv : v ≤ L*t^(3*labelExp)) :
    let j := measurementCost A B C L*t^labelExp
    2 ≤ j ∧ B*t^labelExp ≤ j ∧ Spectrum.cost 2*(A*t^labelExp)*2 ≤ j ∧
      (u+1)+0 ≤ 2^j ∧ (2*(u:ℝ)+v)*2^(L*t^labelExp+C*t^labelExp) ≤ (2:ℝ)^j := by
  intro j
  have h₁ : 1 ≤ t^labelExp := Nat.one_le_pow _ _ (by omega)
  have h₂ : 1 ≤ t^(3*labelExp) := Nat.one_le_pow _ _ (by omega)
  have hr := hu.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega)
    (show 2*labelExp+2 ≤ 3*labelExp by have := Tall.label_lower;omega)))
  let k := 2*C+L+1+3*labelExp
  have he : 2*u+v+1 ≤ 2^(k*t^labelExp) := by
    refine le_trans ?_ (slot_log ht (2*C+L+1))
    rw [add_mul,add_mul,one_mul,mul_assoc 2]
    omega
  have hj : (k+(L+C))*t^labelExp ≤ j :=
    Nat.mul_le_mul_right _ (by unfold k measurementCost;omega)
  have hk : k*t^labelExp ≤ j := (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans hj
  refine ⟨?_,Nat.mul_le_mul_right _ (by unfold measurementCost;omega),?_,
    (show u+1+0 ≤ 2*u+v+1 by omega).trans (he.trans (Nat.pow_le_pow_right (by decide) hk)),?_⟩
  · exact (Nat.le_mul_of_pos_right 2 h₁).trans
      (Nat.mul_le_mul_right _ (by unfold measurementCost;omega))
  · rw [show Spectrum.cost 2*(A*t^labelExp)*2 = 2*Spectrum.cost 2*A*t^labelExp by ring]
    exact Nat.mul_le_mul_right _ (by unfold measurementCost;omega)
  have hc : 2*(u:ℝ)+v ≤ 2^(k*t^labelExp) := by
    exact_mod_cast (show 2*u+v ≤ 2^(k*t^labelExp) by omega)
  apply (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (2:ℝ)^(L*t^labelExp+C*t^labelExp))).trans
  rw [← pow_add,← add_mul L,← add_mul]
  exact pow_le_pow_right₀ (by norm_num) hj

#print axioms slot_log
#print axioms measurement_cost

end Cyclic.Orders.Joint.Response
end
