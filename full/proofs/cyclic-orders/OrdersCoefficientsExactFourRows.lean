import OrdersCoefficientsExactFourTest
import OrdersReturnProb

/-! Parseval in the second step converts the mass of a progression
to a weighted average of masses in its translates. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p n : ℕ} [NeZero p] {f : ZMod p → ℂ} {P : Finset (ZMod p)}

namespace Spectral

lemma chi_plus (a b x : ZMod p) : chi (a+b) x = chi a x * chi b x := by
  rw [chi,add_mul,AddChar.map_add_eq_mul]
  rfl

lemma character_id (a b x y : ZMod p) :
    chi a x * conj (chi b y) = chi (b+a) x * conj (chi b (x+y)) := by
  rw [chi_plus,chi_add,map_mul]
  have he : chi b x * conj (chi b x) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_chi,one_pow,Complex.ofReal_one]
  linear_combination -(chi a x * conj (chi b y))*he

lemma derivative_hat (g : ZMod p → ℂ) (a b : ZMod p) :
    hat (fun y => conj (hat (delta y g) a)) b = conj (hat g (b+a)) * hat g b := by
  simp only [hat,delta,conj_expect,map_mul,expect_mul]
  rw [expect_comm]
  refine expect_congr rfl fun x _ => ?_
  rw [mul_expect]
  apply Fintype.expect_equiv (Equiv.addLeft x)
  simp only [starRingEnd_apply,star_star]
  intro y
  change conj (g x) * g (x+y) * chi a x * conj (chi b y) =
    conj (g x)*chi (b+a) x*(g (x+y)*conj (chi b (x+y)))
  linear_combination (conj (g x) * g (x+y)) * character_id a b x y

lemma derivative_mass (g : ZMod p → ℂ) (a : ZMod p) :
    (𝔼 y, ‖hat (delta y g) a‖^2) = ∑ b, ‖hat g b‖^2 * ‖hat g (b+a)‖^2 := by
  have h := (parseval (fun y => conj (hat (delta y g) a))).symm
  simp only [Complex.norm_conj,derivative_hat,norm_mul,mul_pow] at h
  rw [h]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma row_average (f : ZMod p → ℂ) (P : Finset (ZMod p)) (a : ZMod p) :
    (𝔼 b, ∑ h ∈ P, ‖hat (delta a (delta b f)) h‖^2) =
      ∑ y, ‖hat (delta a f) y‖^2 * (∑ h ∈ P, ‖hat (delta a f) (y+h)‖^2) := by
  simp only [delta_comm f a,expect_sum_comm,derivative_mass,mul_sum]
  exact sum_comm

lemma high_translate (hf : Bdd f) (P : Finset (ZMod p)) (a : ZMod p) :
    ∃ y, (𝔼 b, ∑ h ∈ P, ‖hat (delta a (delta b f)) h‖^2) ≤
      ∑ h ∈ P, ‖hat (delta a f) (y+h)‖^2 := by
  let m := fun y => ∑ h ∈ P, ‖hat (delta a f) (y+h)‖^2
  obtain ⟨y,_,hy⟩ := exists_max_image univ m univ_nonempty
  refine ⟨y,?_⟩
  rw [row_average]
  have hnn : 0 ≤ m y := sum_nonneg fun _ _ => sq_nonneg _
  apply le_trans _ (mul_le_of_le_one_left hnn (spectrum_mass (delta_unit hf a)))
  rw [sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hy i hi) (sq_nonneg _)

theorem select (hn : 1 ≤ n) (hf : Bdd f)
    (h : eps n ≤ 𝔼 a, 𝔼 b, ∑ h ∈ P, ‖hat (delta a (delta b f)) h‖^2) :
    ∃ (D : ZMod p → Prop) (ξ : ZMod p → ZMod p), eps (2*n) ≤ Cube.pr D ∧
      RowMass (2*n) D f ξ P := by
  choose ξ hξ using high_translate hf P
  let m := fun a => ∑ h ∈ P, ‖hat (delta a f) (ξ a+h)‖^2
  have hu (a) : m a ≤ 1 := by
    apply le_trans _ (spectrum_mass (delta_unit hf a))
    rw [← Equiv.sum_comp (Equiv.addLeft (ξ a))]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ P) (fun _ _ _ => sq_nonneg _)
  have he : eps n ≤ 𝔼 a, m a := h.trans (expect_le_expect (fun i _ => hξ i))
  have hm : eps n ≤ (Law.unif _).avg m := by
    simpa only [Fintype.expect_eq_sum_div_card,Law.avg,Law.unif,← mul_sum,div_eq_inv_mul] using he
  exact ⟨_,ξ,Return.heavy m hu hn hm,fun _ h => h⟩

#print axioms row_average
#print axioms select
end Spectral
end Cyclic.Orders.NearFour.Exact
end
