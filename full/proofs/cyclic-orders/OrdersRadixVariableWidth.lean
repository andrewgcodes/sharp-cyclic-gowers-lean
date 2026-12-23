import OrdersRadixOffsetRows
import OrdersApexExactFourDigits

/-! Give each direction its own number of digit positions.
The last digit allows the inclusive endpoint, even for a direction
whose index takes only the values zero and one. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
open Nil (Vec Model)
open ArrayLift (IntegerLaw SignedAxes Layer profile JointPoly JointFamily Sample jointGrading)
open Response (Point)
open Sharp (eps)
open Cube (pr)
open NearFour.Sweep (Seed)
variable {p P a r U C B n j : ℕ} {axis : Fin r → Fin 3} {width : Fin r → ℕ}
  {M : Measurements p P width} {z : Seed P} {H : Fin r → Table p n}
  {D E S : Point (ZMod p) → Prop}
open NearFour.Exact.Pivot (signed signed_bound recombine)
open ArrayLift (digitLine)
variable {I G : Type} [Fintype I] [AddCommGroup G] {J K L : ℕ} {b : I → ℕ}


abbrev Places (n : ℕ) (b : I → ℕ) := Σ i, Fin (b i / n + 1)

lemma place_length (hn : 1 ≤ n) {q : ℕ} {z : ℤ} (hz : z.natAbs ≤ 2^q) :
    z.natAbs < (2^n)^(q/n+1) := by
  rw [← pow_mul]
  exact hz.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_mul_div_succ q hn))

theorem place_count (hn : 1 ≤ n) (hi : Fintype.card I ≤ J*n)
    (hb : ∑ i, b i ≤ U*n^2) : Fintype.card (Places n b) ≤ (U+J)*n := by
  simp only [Places,Fintype.card_sigma,Fintype.card_fin]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n from hn)
  rw [Finset.sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one,mul_add,Finset.mul_sum]
  have he : (∑ i, n*(b i/n)) ≤ ∑ i, b i :=
    sum_le_sum fun i _ => Nat.mul_div_le _ _
  exact (Nat.add_le_add (he.trans hb) (Nat.mul_le_mul_left n hi)).trans_eq (by ring)

lemma signed_action (hn : 1 ≤ n) {q : ℕ} {z : ℤ} (hz : z.natAbs ≤ 2^q) (g : G) :
    (∑ j : Fin (q/n+1), signed (2^n) j.val z • (((2:ℤ)^n)^j.val • g)) = z • g := by
  have hd : ∑ j : Fin (q/n+1), ((2:ℤ)^n)^j.val * signed (2^n) j.val z = z := by
    exact_mod_cast recombine z (place_length hn hz)
  simp only [← mul_smul,mul_comm (signed _ _ _),← sum_smul,hd]

#print axioms place_length
#print axioms place_count
#print axioms signed_action

end Cyclic.Orders.Joint.Radix
end
