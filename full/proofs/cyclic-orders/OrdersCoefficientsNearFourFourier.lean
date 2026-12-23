import OrdersCoefficientsNearFourWalk

/-! Fourier energy of a graph-valued measure with a finite horizontal
group. Only horizontal orthogonality is used. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric
open Finset
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {I G Y : Type} [Fintype I] [AddCommGroup G] [Fintype Y]
  {p : ℕ} [NeZero p]

def energy (μ : Law I) (X : I → ZMod p × G) (S : I → Prop) (χ : G →+ UnitAddCircle) :=
  ∑ a : ZMod p, ‖coeff μ X S (joint a χ)‖^2

lemma sq_coeff (μ : Law I) (X : I → G) (S : I → Prop) (χ : G →+ UnitAddCircle) :
    (↑(‖coeff μ X S χ‖^2):ℂ) =
    ∑ i, ∑ j, (mass μ S i:ℂ)*mass μ S j * turn (χ (X i-X j)) := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,coeff,map_sum]
  simp only [map_mul,Complex.conj_ofReal,map_sub,turn_sub]
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma energy_eq (μ : Law I) (X : I → ZMod p × G) (S : I → Prop) (χ : G →+ UnitAddCircle) :
    energy μ X S χ =
    p * (∑ i, ∑ j, if (X i).1 = (X j).1 then
      mass μ S i * mass μ S j * (turn (χ ((X i).2-(X j).2))).re else 0) := by
  have hc : (energy μ X S χ:ℂ) =
      ∑ i, ∑ j, if (X i).1 = (X j).1 then
        (p:ℂ) * ((mass μ S i:ℂ)*mass μ S j * turn (χ ((X i).2-(X j).2))) else 0 := by
    simp only [energy,Complex.ofReal_sum,sq_coeff,joint_eq,Prod.fst_sub,Prod.snd_sub]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← mul_sum,← sum_mul,Gowers.chi_orthogonal]
    simp only [sub_eq_zero]
    split <;> ring
  have h := congrArg Complex.re hc
  simp only [Complex.ofReal_re,Complex.re_sum,apply_ite Complex.re,Complex.zero_re,
    ← Complex.ofReal_mul,← Complex.ofReal_natCast,Complex.re_ofReal_mul] at h
  rw [h]
  simp only [mul_sum,mul_ite,mul_zero,← mul_assoc]

lemma energy_bound (μ : Law I) (X : I → ZMod p × G) (S : I → Prop) (χ : G →+ UnitAddCircle)
    (hX : Function.Injective (Prod.fst ∘ X)) {R : ℝ} (hR : 0 ≤ R)
    (hμ : ∀ i, S i → μ.mass i ≤ R/p) : energy μ X S χ ≤ R := by
  rw [energy_eq]
  have hi (i j) : (X i).1 = (X j).1 ↔ j = i :=
    ⟨fun h => (hX h).symm,fun h => h ▸ rfl⟩
  simp only [hi,sum_ite_eq',mem_univ,if_true,sub_self,map_zero,turn_zero,Complex.one_re,mul_one]
  have hp : (0:ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hs (i) : mass μ S i ≤ R/p := by
    unfold mass
    split
    · exact hμ _ ‹_›
    · positivity
  rw [← le_div_iff₀' hp]
  apply (sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_right (hs i)
    (mass_nn μ S i))).trans
  rw [← mul_sum,mass_sum]
  exact mul_le_of_le_one_right (by positivity) (μ.probability_le_one _)

lemma positive_kernel (χ : Y → G →+ UnitAddCircle) (v : G) :
    0 ≤ 𝔼 a : Y, 𝔼 b : Y, (turn ((χ a-χ b) v)).re := by
  let z := fun a => turn (χ a v)
  have he : (𝔼 a : Y, 𝔼 b : Y, turn ((χ a-χ b) v)) = (𝔼 a, z a) * conj (𝔼 a, z a) := by
    simp only [AddMonoidHom.sub_apply,turn_sub,← expect_mul,← mul_expect,z,← Gowers.conj_expect]
  simp only [← Complex.re_expect]
  rw [he,Complex.mul_conj,Complex.ofReal_re]
  exact Complex.normSq_nonneg _

#print axioms energy_eq
#print axioms energy_bound
#print axioms positive_kernel
end Cyclic.Orders.NearFour.Metric
end
