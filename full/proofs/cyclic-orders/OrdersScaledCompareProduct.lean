import OrdersScaledCompareOne

/-! The product of the fixed denominators and the
common live denominator is bounded before the translated
partners are sampled. -/
noncomputable section
namespace Cyclic.Orders.Joint.ScaledPair
open Finset Denom.Exact
open Ordered (Idx Row PrefixOK PrefixErr slice)
open NearFour (Vec Formal Lifts)
open NearFour.Metric (Close)
open Walks (Palette)
open Cube (pr pr_mono)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {G Z : Type} [AddCommGroup G] [AddCommGroup Z] [Module ℝ Z]
    {n m p r d k l s b a c j : ℕ}
    {π : Vec r →+ G} {cover : Z →+ G}
    {F : ZMod p → ZMod p → G}
variable [Fact (Nat.Prime p)] {E : Table π n m F} {D : ℕ} {w : Formal (ZMod p)}

section
def budget (m j : ℕ) := j + m*(j+j)

theorem denominator {q : ℕ} (hq : 1 ≤ q) (h : q ≤ 2^j)
    (s t : Fin b → ℕ) (hs : ∀ i, 1 ≤ s i) (hs' : ∀ i, s i ≤ 2^j)
    (ht : ∀ i, 1 ≤ t i) (ht' : ∀ i, t i ≤ 2^j) :
    ∃ D : ℕ, 1 ≤ D ∧ D ≤ 2^(budget b j) ∧ q ∣ D ∧ ∀ i, s i ∣ D ∧ t i ∣ D := by
  let f := fun i => s i*t i
  have h₀ : 0 < ∏ i, f i := prod_pos (fun i _ => Nat.mul_pos (hs i) (ht i))
  have h₁ : (∏ i, f i) ≤ 2^(b*(j+j)) := by
    have hh (i : Fin b) (_ : i ∈ univ) : f i ≤ 2^(j+j) := by
      rw [pow_add];exact Nat.mul_le_mul (hs' i) (ht' i)
    apply (prod_le_prod' hh).trans_eq
    rw [prod_const,card_univ,Fintype.card_fin,← pow_mul,mul_comm (j+j)]
  refine ⟨q*(∏ i, f i),Nat.mul_pos hq h₀,?_,dvd_mul_right ..,?_⟩
  · rw [budget,pow_add]
    exact Nat.mul_le_mul h h₁
  intro i
  have hd : f i ∣ q*(∏ i, f i) := dvd_mul_of_dvd_right (dvd_prod_of_mem f (mem_univ i)) _
  exact ⟨dvd_trans (dvd_mul_right ..) hd,dvd_trans (dvd_mul_left ..) hd⟩

#print axioms denominator
end

end Cyclic.Orders.Joint.ScaledPair
end
