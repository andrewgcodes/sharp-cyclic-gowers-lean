import OrdersDropFlagFourier

/-! Split each retained endpoint among the individual frequencies in its
heavy translate, according to their spectral mass. Each resulting cluster
lies in a translate of −P, so its squared modulus has spectrum in P−P. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers
open scoped Classical Pointwise BigOperators ComplexConjugate
set_option autoImplicit false
namespace Cluster
variable {p : ℕ} [NeZero p]

def σ (F : ZMod p → ℂ) (ρ : ZMod p) : ℝ := ‖hat F ρ‖^2

lemma σ_nn (F : ZMod p → ℂ) (ρ : ZMod p) : 0 ≤ σ F ρ := sq_nonneg _

lemma total {F : ZMod p → ℂ} (hF : Bdd F) : ∑ ρ, σ F ρ ≤ 1 :=
  spectrum_mass hF

variable (P : Finset (ZMod p)) (F G : ZMod p → ℂ) (τ : ℝ)

def mass (ρ : ZMod p) : ℝ := ∑ ξ ∈ P, σ F (ρ+ξ)

lemma mass_eq (ρ : ZMod p) :
    (∑ j, if j-ρ ∈ P then σ F j else 0) = mass P F ρ := by
  calc
    _ = ∑ ξ, if ξ ∈ P then σ F (ρ+ξ) else 0 :=
      (Fintype.sum_equiv (Equiv.addLeft ρ) _ _ (fun ξ => by simp)).symm
    _ = _ := by rw [sum_ite_mem,univ_inter]; rfl

def keep (ρ : ZMod p) := if τ ≤ mass P F ρ then hat G ρ else 0

def part (j ρ : ZMod p) :=
  if j-ρ ∈ P then keep P F G τ ρ / (mass P F ρ : ℂ) else 0

lemma part_support (j ρ : ZMod p) : part P F G τ j ρ ≠ 0 → j-ρ ∈ P := by
  intro h
  by_contra h'
  exact h (if_neg h')

lemma restore (hτ : 0 < τ) (ρ : ZMod p) :
    (∑ j, (σ F j:ℂ) * part P F G τ j ρ) = keep P F G τ ρ := by
  let b := keep P F G τ ρ / (mass P F ρ:ℂ)
  have he (j) : (σ F j:ℂ)*part P F G τ j ρ =
      ((if j-ρ ∈ P then σ F j else 0:ℝ):ℂ)*b := by
    by_cases h : j-ρ ∈ P <;> simp [part,b,h]
  simp_rw [he]
  rw [←sum_mul,←Complex.ofReal_sum,mass_eq]
  by_cases h : τ ≤ mass P F ρ
  · exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr ((hτ.trans_le h).ne'))
  · simp [b,keep,h]

lemma charge (hτ : 0 < τ) (ρ : ZMod p) :
    τ * (∑ j, σ F j * ‖part P F G τ j ρ‖^2) ≤ σ G ρ := by
  let b := ‖keep P F G τ ρ / (mass P F ρ : ℂ)‖^2
  have he (j) : σ F j * ‖part P F G τ j ρ‖^2 =
      (if j-ρ ∈ P then σ F j else 0)*b := by
    by_cases h : j-ρ ∈ P <;> simp [part,b,h]
  simp_rw [he]
  rw [←sum_mul,mass_eq]
  by_cases h : τ ≤ mass P F ρ
  · have hp := hτ.trans_le h
    simp only [b,keep,if_pos h,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hp,div_pow,σ]
    change τ * (mass P F ρ * (‖hat G ρ‖^2 / mass P F ρ ^ 2)) ≤ _
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg ‖hat G ρ‖)]
  · simpa [b,keep,h] using σ_nn G ρ

lemma weighted_block (hτ : 0 < τ) (ξ y : ZMod p) :
    (∑ j, (σ F j:ℂ) * block F (part P F G τ j) ξ y) =
      block F (keep P F G τ) ξ y := by
  simp only [block,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro ρ _
  rw [←restore P F G τ hτ ρ,map_sum,mul_sum,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul,Complex.conj_ofReal]
  ring

lemma jensen {I : Type} [Fintype I] (w : I → ℝ) (f : I → ℂ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i ≤ 1) :
    ‖∑ i, (w i:ℂ)*f i‖^2 ≤ ∑ i, w i*‖f i‖^2 := by
  have hc := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r:=fun i => w i*‖f i‖)
    (f:=w) (g:=fun i => w i*‖f i‖^2) (fun i _ => hw i)
    (fun i _ => mul_nonneg (hw i) (sq_nonneg _)) (fun i _ => le_of_eq (by ring))
  have hh := norm_sum_le univ (fun i => (w i:ℂ)*f i)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw _)] at hh
  exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans (hc.trans
    (mul_le_of_le_one_left (sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)) ht))

end Cluster
end Cyclic.Orders.Flag
end
