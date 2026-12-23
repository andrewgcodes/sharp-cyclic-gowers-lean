import OrdersPinFive
import OrdersJointFive
import OrdersNetworkFlagLast

/-! A single autocorrelation weight for every frequency. At an
unselected frequency the summand is still nonnegative. -/
noncomputable section
namespace Cyclic.Orders.Joint.Pin
open Finset
open scoped Classical BigOperators ComplexConjugate Pointwise
set_option autoImplicit false

open Gowers
open Cyclic.Orders.Flag (avg X der)
variable {G : Type} [AddCommGroup G] {p k r : ℕ} [NeZero p]

def coeffTest (S : Finset (ZMod p)) (x : ZMod p → G) (k : ℕ) (V : ZMod p → ℂ)
    (a b : ZMod p) : ℂ :=
  if a ∈ S then if b ∈ S then
    conj (V a) * V b * ((count (fun s : S => x s) (x a - x b) / (p:ℝ):ℝ):ℂ)^k
  else 0 else 0

def site (S : Finset (ZMod p)) (V : ZMod p → ℂ) (ξ : ZMod p) (a : S) :=
  chi ξ a * conj (V a)

theorem frequency (S : Finset (ZMod p)) (x : ZMod p → G) (k : ℕ) (V : ZMod p → ℂ)
    (ξ : ZMod p) :
    (𝔼 a, 𝔼 b, chi ξ (a-b) * coeffTest S x k V a b).re =
      score (fun s : S => x s) p k (site S V ξ) := by
  let F := fun a b : ZMod p => chi ξ (a-b) * conj (V a) * V b *
    (count (fun s : S => x s) (x a - x b) : ℂ)^k
  have eq (a b : ZMod p) :
      chi ξ (a-b) * coeffTest S x k V a b =
        if a ∈ S then if b ∈ S then F a b / (p:ℂ)^k else 0 else 0 := by
    unfold coeffTest F
    split_ifs <;> simp [Complex.ofReal_div,div_pow,mul_div_assoc,mul_assoc]
  have hx (H : ZMod p → ℂ) : (∑ a, if a ∈ S then H a else 0) = ∑ a : S, H a := by
    rw [← sum_filter, sum_coe_sort,filter_mem_eq_inter,univ_inter]
  simp_rw [eq,Fintype.expect_eq_sum_div_card,ZMod.card]
  have hh (a : ZMod p) :
      (∑ b, if a ∈ S then if b ∈ S then F a b / (p:ℂ)^k else 0 else 0) / (p:ℂ) =
        if a ∈ S then (∑ b : S, F a b / (p:ℂ)^k) / (p:ℂ) else 0 := by
    by_cases h : a ∈ S
    · simp only [if_pos h]
      rw [hx (fun b => F a b / (p:ℂ)^k)]
    simp [h]
  simp_rw [hh]
  rw [hx (fun a => (∑ b : S, F a b / (p:ℂ)^k) / (p:ℂ))]
  have he (a b : S) : F a b =
      site S V ξ a * conj (site S V ξ b) * (count (fun s : S => x s) (x a-x b):ℂ)^k := by
    unfold F site
    rw [chi_sub,map_mul,Complex.conj_conj]
    ring
  simp_rw [he,← sum_div]
  rw [div_div,div_div,← mul_assoc,← pow_succ,← pow_succ]
  unfold score moment
  rw [← Complex.ofReal_natCast,← Complex.ofReal_pow,Complex.div_ofReal_re]

theorem weighted_identity (S : Finset (ZMod p)) (x : ZMod p → G) (k : ℕ)
    (V : ZMod p → ℂ) (f : ZMod p → ℂ) (h : X p r) :
    (𝔼 a, 𝔼 b, avg f (Fin.cons (a-b) h : X p (r+1)) * coeffTest S x k V a b).re =
      ∑ ξ, ‖hat (der f h) ξ‖^2 * score (fun s : S => x s) p k (site S V ξ) := by
  simp only [Flag.BoxSmooth.avg_cons,autocorr_expansion,sum_mul,mul_assoc,expect_sum_comm,
    ← mul_expect,Complex.re_sum,Complex.re_ofReal_mul,frequency]

theorem positive (S : Finset (ZMod p)) (x : ZMod p → G) (k : ℕ)
    (V : ZMod p → ℂ) (f : ZMod p → ℂ) (h : X p r) :
    0 ≤ (𝔼 a, 𝔼 b, avg f (Fin.cons (a-b) h : X p (r+1)) * coeffTest S x k V a b).re := by
  rw [weighted_identity]
  exact sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (score_nonneg _ (Nat.cast_pos.mpr (NeZero.pos p)) _ _)

#print axioms frequency
#print axioms weighted_identity
#print axioms positive
end Cyclic.Orders.Joint.Pin
end
