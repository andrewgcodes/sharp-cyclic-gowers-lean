import OrdersCoefficientsNearFourMoves

/-! The first summand of an alternating walk is trimmed once. All
remaining summands still give the full power decay on the complement
of the large spectrum. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric
open Finset Balls
open scoped Classical ComplexConjugate
set_option autoImplicit false
variable {I G : Type} [Fintype I] [AddCommGroup G]

def mass (p : Law I) (S : I → Prop) (i : I) := if S i then p.mass i else 0
def coeff (p : Law I) (X : I → G) (S : I → Prop) (χ : G →+ UnitAddCircle) :=
  ∑ i, (mass p S i:ℂ)*turn (χ (X i))

lemma mass_nn (p : Law I) (S : I → Prop) (i : I) : 0 ≤ mass p S i := by
  unfold mass
  split
  · exact p.nn _
  · exact le_rfl

lemma mass_sum (p : Law I) (S : I → Prop) :
    ∑ i, mass p S i = p.probability S := by
  simp only [mass,Law.probability,Law.avg,mul_ite,mul_one,mul_zero]

lemma norm_transform (p : Law I) (X : I → G) (χ : G →+ UnitAddCircle) :
    ‖transform p X χ‖ ≤ 1 := norm_mean _ _ (fun _ => (norm_turn _).le)

namespace Walk
variable (p : Law I) (X : I → G) (S : I → Prop) (χ : G →+ UnitAddCircle)

def good (S : I → Prop) : (n : ℕ) → Tree I n → Prop
  | 0 => S
  | n+1 => fun z : Tree I n × Tree I n => good S n z.1

theorem probability (n : ℕ) : (powerLaw p n).probability (good S n) = p.probability S := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((powerLaw p n).prod (powerLaw p n)).probability (fun z => good S n z.1) = _
    rw [Law.probability,Law.avg_prod]
    refine Eq.trans ?_ ih
    apply Law.avg_congr
    intro i _
    exact (powerLaw p n).avg_const (if good S n i then 1 else 0)

def whole (n : ℕ) := transform (powerLaw p n) (walk X n) χ
def cut (n : ℕ) := coeff (powerLaw p n) (walk X n) (good S n) χ

lemma step (n : ℕ) : cut p X S χ (n+1) = cut p X S χ n * conj (whole p X χ n) := by
  change coeff ((powerLaw p n).prod (powerLaw p n)) (diff (walk X n) (walk X n))
    (fun z => good S n z.1) χ = _
  simp only [coeff,Fintype.sum_prod_type,mass,Law.prod_mass,diff,map_sub,turn_sub,
    cut,whole,transform,mean,map_sum,map_mul,Complex.conj_ofReal,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  split <;> push_cast <;> ring

lemma all_step (n : ℕ) : whole p X χ (n+1) = whole p X χ n * conj (whole p X χ n) := by
  change transform ((powerLaw p n).prod (powerLaw p n)) (diff (walk X n) (walk X n)) χ = _
  simp only [whole,transform,mean,Fintype.sum_prod_type,Law.prod_mass,diff,map_sub,turn_sub,
    map_sum,map_mul,Complex.conj_ofReal,sum_mul,mul_sum,Complex.ofReal_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma whole_pow (n l : ℕ) : ‖whole p X χ (n+l)‖ = ‖whole p X χ n‖^(2^l) := by
  induction l with
  | zero => simp
  | succ l ih => rw [← Nat.add_assoc,all_step,norm_mul,Complex.norm_conj,ih,pow_succ,pow_mul,sq]

lemma decay (n l : ℕ) :
    ‖cut p X S χ (n+l)‖ = ‖cut p X S χ n‖ * ‖whole p X χ n‖^(2^l-1) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [← Nat.add_assoc,step,norm_mul,Complex.norm_conj,ih,whole_pow p X χ n l,
      mul_assoc,← pow_add]
    have h : 0 < (2:ℕ)^l := by positivity
    rw [pow_succ]
    congr 2
    omega

lemma bound (n : ℕ) : ‖cut p X S χ n‖ ≤ ‖coeff p X S χ‖ := by
  simpa only [zero_add,show cut p X S χ 0 = coeff p X S χ from rfl] using
    (decay p X S χ 0 n).le.trans (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (norm_transform _ _ _)))

lemma small (n l : ℕ) (h : ‖whole p X χ n‖ ≤ 1/2) :
    ‖cut p X S χ (n+l)‖ ≤ ‖coeff p X S χ‖ * Sharp.eps (2^l-1) := by
  rw [decay,Sharp.eps,← one_pow (2^l-1) (M := ℝ),← div_pow]
  exact mul_le_mul (bound p X S χ n) (pow_le_pow_left₀ (norm_nonneg _) h _)
    (by positivity) (norm_nonneg _)

#print axioms decay
#print axioms small
end Walk
end Cyclic.Orders.NearFour.Metric
end
