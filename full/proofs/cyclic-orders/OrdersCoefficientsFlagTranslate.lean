import OrdersFlagDefs
import OrdersCoefficientsExactFourRows
import GowersShift

/-! Parseval along a single shared translation, before choosing a mask. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers NearFour.Exact
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate Pointwise
set_option autoImplicit false
variable {p r n m L : ℕ} [NeZero p]

namespace Shift

def pair (f g : ZMod p → ℂ) (c x : ZMod p) := f x * conj (g (x+c))

omit [NeZero p] in
theorem translated (f : ZMod p → ℂ) (G : Word r → ZMod p → ℂ)
    (c : ZMod p) (h : X p r) :
    corner (fun z => pair f (G z) c) h = pair (der f h) (corner G h) c := by
  funext x
  simp only [pair,der,corner,twist_mul,twist_conj,prod_mul_distrib,map_prod]
  congr 1
  apply prod_congr rfl
  intro z _
  rw [vertex,vertex,add_right_comm]

lemma pair_hat (f g : ZMod p → ℂ) (a b : ZMod p) :
    hat (fun c => conj (hat (pair f g c) a)) b = conj (hat f (b+a)) * hat g b := by
  simp only [hat,pair,conj_expect,map_mul,expect_mul]
  rw [expect_comm]
  refine expect_congr rfl fun x _ => ?_
  rw [mul_expect]
  apply Fintype.expect_equiv (Equiv.addLeft x)
  simp only [starRingEnd_apply,star_star]
  intro c
  change conj (f x) * g (x+c) * chi a x * conj (chi b c) =
    conj (f x)*chi (b+a) x*(g (x+c)*conj (chi b (x+c)))
  linear_combination (conj (f x) * g (x+c)) * Spectral.character_id a b x c

lemma diagonal (f g : ZMod p → ℂ) (a : ZMod p) :
    ∑ b, ‖hat f (b+a)‖^4 * ‖hat g b‖^4 ≤ 𝔼 c, ‖hat (pair f g c) a‖^4 := by
  have hp := parseval (fun c => conj (hat (pair f g c) a))
  simp only [Complex.norm_conj,pair_hat,norm_mul,mul_pow] at hp
  have hj := expect_power (fun c => ‖hat (pair f g c) a‖^2) (fun _ => sq_nonneg _)
    (by decide : 0 < 2)
  rw [← hp] at hj
  have hs := (sum_sq_le_sq_sum_of_nonneg
    (s := univ) (f := fun b => ‖hat f (b+a)‖^2 * ‖hat g b‖^2)
    (fun _ _ => by positivity)).trans hj
  simpa only [mul_pow,← pow_mul] using hs

theorem packets (f g : ZMod p → ℂ) (P Q : Finset (ZMod p)) (Γ u : ZMod p) :
    (∑ ξ ∈ P, ‖hat f (Γ+u+ξ)‖^4) * (∑ ν ∈ Q, ‖hat g (Γ+ν)‖^4) ≤
      𝔼 c, ∑ σ ∈ P-Q, ‖hat (pair f g c) (u+σ)‖^4 := by
  rw [expect_sum_comm]
  apply le_trans _ (sum_le_sum fun σ (_ : σ ∈ P-Q) => diagonal f g (u+σ))
  rw [mul_sum,sum_comm (s := P-Q)]
  let F := fun b σ => ‖hat f (b+(u+σ))‖^4 * ‖hat g b‖^4
  have hh : ∑ ν ∈ Q, ∑ σ ∈ P-Q, F (Γ+ν) σ ≤ ∑ b, ∑ σ ∈ P-Q, F b σ := by
    rw [← Equiv.sum_comp (Equiv.addLeft Γ) (fun b => ∑ σ ∈ P-Q, F b σ)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ Q)
      (fun _ _ _ => sum_nonneg fun _ _ => by dsimp [F]; positivity)
  apply le_trans _ hh
  refine sum_le_sum fun ν hν => ?_
  rw [sum_mul]
  let J := P.image (fun ξ => ξ-ν)
  have hs : J ⊆ P-Q := by
    intro σ hσ
    obtain ⟨ξ,hξ,rfl⟩ := mem_image.mp hσ
    exact mem_sub.mpr ⟨ξ,hξ,ν,hν,rfl⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := F (Γ+ν)) hs
    (fun _ _ _ => by dsimp [F]; positivity))
  unfold J
  rw [sum_image (fun x _ y _ h => sub_left_inj.mp h)]
  apply le_of_eq
  refine sum_congr rfl fun ξ _ => ?_
  dsimp [F]
  rw [show Γ+ν+(u+(ξ-ν)) = Γ+u+ξ by abel]

#print axioms packets
end Shift
end Cyclic.Orders.Flag
end
