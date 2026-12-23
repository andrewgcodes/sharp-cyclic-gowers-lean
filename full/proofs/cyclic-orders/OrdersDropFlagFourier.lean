import GowersFourier
import GowersSlots

/-! Fourier calculations for the one-axis box estimate. Truncation is
performed on the unshifted endpoint only. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers
open scoped Classical Pointwise BigOperators ComplexConjugate
set_option autoImplicit false
namespace Cluster
variable {p : ℕ} [NeZero p]

def wave (c : ZMod p → ℂ) (x : ZMod p) := ∑ ρ, c ρ * chi ρ x

lemma chi_plus (a b x : ZMod p) : chi (a+b) x = chi a x * chi b x := by
  simp only [chi,add_mul,AddChar.map_add_eq_mul]

lemma chi_minus (a b x : ZMod p) : chi (a-b) x = chi a x * conj (chi b x) := by
  rw [sub_eq_add_neg,chi_plus,chi_neg_left]

lemma wave_hat (c : ZMod p → ℂ) : hat (wave c) = c := by
  funext a
  simp only [wave,hat,sum_mul,mul_assoc,←chi_minus,expect_sum_comm,←mul_expect,
    chi_expect,sub_eq_zero,mul_ite,mul_zero,mul_one,sum_ite_eq',mem_univ,if_true]

lemma wave_energy (c : ZMod p → ℂ) : (𝔼 x, ‖wave c x‖^2) = ∑ ρ, ‖c ρ‖^2 := by
  rw [←Gowers.parseval,wave_hat]

lemma shift (F : ZMod p → ℂ) (y ξ : ZMod p) :
    hat (fun x => F (x+y)) ξ = hat F ξ * chi ξ y := by
  rw [hat,hat,expect_mul]
  apply Fintype.expect_equiv (Equiv.addRight y)
  intro x
  have hu : conj (chi ξ y) * chi ξ y = 1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_chi,one_pow,Complex.ofReal_one]
  simp only [Equiv.coe_addRight,chi_add,map_mul,mul_assoc,hu,mul_one]

def block (F c : ZMod p → ℂ) (ξ : ZMod p) (y : ZMod p) :=
  ∑ ρ, hat F (ρ+ξ) * conj (c ρ) * chi (ρ+ξ) y

lemma block_eq (F c : ZMod p → ℂ) (ξ y : ZMod p) :
    block F c ξ y = hat (fun x => F (x+y) * conj (wave c x)) ξ := by
  unfold block
  conv_rhs =>
    simp only [hat,wave,map_sum,map_mul,mul_sum,sum_mul,expect_sum_comm]
  refine sum_congr rfl fun ρ _ => ?_
  rw [mul_right_comm (hat F _),←shift F y (ρ+ξ),hat,expect_mul]
  apply expect_congr rfl
  intro x _
  rw [chi_plus,map_mul]
  ring

lemma original (F G : ZMod p → ℂ) (ξ y : ZMod p) :
    block F (hat G) ξ y = hat (fun x => F (x+y) * conj (G x)) ξ := by
  rw [block_eq]
  simp only [wave,inversion]

lemma block_energy (F c : ZMod p → ℂ) (ξ : ZMod p) :
    (𝔼 y, ‖block F c ξ y‖^2) = ∑ ρ, ‖c ρ‖^2 * ‖hat F (ρ+ξ)‖^2 := by
  let v := fun ρ => hat F (ρ+ξ) * conj (c ρ)
  have he (y) : block F c ξ y = wave v y * chi ξ y := by
    simp only [block,wave,sum_mul,v,chi_plus,mul_assoc]
  simp only [he,norm_mul,norm_chi,mul_one,wave_energy,v,Complex.norm_conj,mul_pow]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

lemma row_bound {F : ZMod p → ℂ} (hF : Bdd F) (P : Finset (ZMod p)) (c : ZMod p → ℂ)
    (y : ZMod p) : ∑ ξ ∈ P, ‖block F c ξ y‖^2 ≤ ∑ ρ, ‖c ρ‖^2 := by
  apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ P) (fun _ _ _ => sq_nonneg _))
  simp only [block_eq]
  rw [Gowers.parseval,←wave_energy]
  refine expect_le_expect fun x _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [norm_mul,Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (hF _)

lemma block_sub (F c b : ZMod p → ℂ) (ξ y : ZMod p) :
    block F c ξ y - block F b ξ y = block F (c-b) ξ y := by
  simp only [block,Pi.sub_apply,map_sub,mul_sub,sub_mul,sum_sub_distrib]

lemma block_support (F c : ZMod p → ℂ) (P : Finset (ZMod p)) (j ξ τ : ZMod p)
    (hc : ∀ ρ, c ρ ≠ 0 → j-ρ ∈ P) (hτ : τ ∉ P-P) :
    hat (fun y => (↑(‖block F c ξ y‖^2):ℂ)) τ = 0 := by
  rw [hat]
  simp only [←Complex.normSq_eq_norm_sq,←Complex.mul_conj,block,map_sum,
    mul_sum,sum_mul,expect_sum_comm]
  apply sum_eq_zero
  intro v _
  apply sum_eq_zero
  intro u _
  by_cases hu : c u = 0
  · simp [hu]
  by_cases hv : c v = 0
  · simp [hv]
  have hn : (u+ξ)-(v+ξ)-τ ≠ 0 := by
    intro he
    exact hτ (mem_sub.mpr ⟨j-v,hc v hv,j-u,hc u hu,by rw [←sub_eq_zero.mp he]; abel⟩)
  let A := hat F (u+ξ)*conj (c u)*conj (hat F (v+ξ)*conj (c v))
  suffices (𝔼 y, A * chi ((u+ξ)-(v+ξ)-τ) y) = 0 by
    refine Eq.trans (expect_congr rfl fun y _ => ?_) this
    rw [map_mul,chi_minus,chi_minus]
    unfold A
    ring
  rw [←mul_expect,chi_expect,if_neg hn,mul_zero]

end Cluster
end Cyclic.Orders.Flag
end
