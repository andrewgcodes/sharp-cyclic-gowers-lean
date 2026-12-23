import OrdersPinMatched

/-! Compress the k comparison factors against the distinguished
point pair. The total matching error is linear in k. -/
noncomputable section
namespace Cyclic.Orders.Joint.Pin
open Finset
open scoped Classical BigOperators ComplexConjugate Pointwise
set_option autoImplicit false

variable {X G : Type} [Fintype X] [AddCommGroup G] {k : ℕ}

private lemma prod_error {I : Type} (s : Finset I) (f g : I → ℂ)
    {p ε : ℝ} (hp : 0 ≤ p) (hε : 0 ≤ ε) (hf : ∀ i, ‖f i‖ ≤ p)
    (hg : ∀ i, ‖g i‖ ≤ p) (he : ∀ i, ‖f i - g i‖ ≤ p*ε) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ p^s.card * (s.card*ε) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (g i * ∏ j ∈ s, f j) _).trans
    rw [← sub_mul,← mul_sub,norm_mul,norm_mul]
    have ht : ‖∏ j ∈ s, f j‖ ≤ p^s.card := by
      rw [norm_prod,← prod_const]
      exact prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => hf _)
    exact (add_le_add (mul_le_mul (he i) ht (norm_nonneg _) (by positivity))
      (mul_le_mul (hg i) ih (norm_nonneg _) hp)).trans_eq (by ring)

def moment (x : X → G) (k : ℕ) (f : X → ℂ) : ℝ :=
  (∑ a, ∑ b, f a * conj (f b) * (count x (x a - x b):ℂ)^k).re

lemma moment_nn (x : X → G) (k : ℕ) (f : X → ℂ) : 0 ≤ moment x k f := by
  have h := collision_nn (tag k x) (weight f (fun _ _ => 1))
  rw [factor] at h
  have hc (d : G) : coeff x (fun _ => 1) d = (count x d:ℂ) := by
    simp [coeff,count]
  simpa only [hc,prod_const,card_univ,Fintype.card_fin,moment] using h

lemma collision_upper {x : X → G} {p ε : ℝ} (hx : Function.Injective x)
    (hc : Fintype.card X ≤ p) (hε : 0 ≤ ε) (f : X → ℂ) (g : Fin k → X → ℂ)
    (hf : Gowers.Bdd f) (hg : ∀ i, Gowers.Bdd (g i)) (hm : ∀ i, Matched x (g i) ε) :
    (collision (tag k x) (weight f g)).re ≤
      moment x k (fun a => f a * ∏ i, g i a) + p^(k+2) * (k*ε) := by
  have hp : 0 ≤ p := (Nat.cast_nonneg _).trans hc
  have single (a b : X) :
      (f a * conj (f b) * ∏ i, coeff x (g i) (x a - x b)).re ≤
        ((f a * ∏ i, g i a) * conj (f b * ∏ i, g i b) *
          (count x (x a - x b):ℂ)^k).re + p^k*(k*ε) := by
    let c := count x (x a - x b)
    have hc₀ : 0 ≤ c := count_nn _ _
    have hc₁ : c ≤ p := (count_le hx _).trans hc
    let u := fun i => (c:ℂ) * (g i a * conj (g i b))
    have hu (i) : ‖u i‖ ≤ p := by
      rw [show u i = (c:ℂ) * (g i a * conj (g i b)) from rfl,
        norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc₀,norm_mul,Complex.norm_conj]
      exact (mul_le_of_le_one_right hc₀ (mul_le_one₀ (hg _ _) (norm_nonneg _) (hg _ _))).trans hc₁
    have ht := prod_error univ (fun i => coeff x (g i) (x a - x b)) u hp hε
      (fun i => (coeff_bound x (hg i) _).trans hc₁) hu
      (fun i => ((hm i).estimate a b).trans (mul_le_mul_of_nonneg_right hc₁ hε))
    rw [card_univ,Fintype.card_fin] at ht
    have e : (f a * ∏ i, g i a) * conj (f b * ∏ i, g i b) * (c:ℂ)^k =
        f a * conj (f b) * ∏ i, u i := by
      simp only [u,map_mul,map_prod,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
      ring
    rw [← sub_le_iff_le_add',← Complex.sub_re,e,← mul_sub]
    apply (Complex.re_le_norm _).trans
    rw [norm_mul,norm_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (mul_le_one₀ (hf a) (norm_nonneg _) (hf b))).trans ht
  rw [factor,moment,Complex.re_sum,Complex.re_sum]
  simp_rw [Complex.re_sum]
  apply (sum_le_sum fun a _ => sum_le_sum fun b _ => single a b).trans
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  apply add_le_add le_rfl
  calc
    _ ≤ p * (p * (p^k*(k*ε))) := by gcongr
    _ = _ := by ring

#print axioms moment_nn
#print axioms collision_upper
end Cyclic.Orders.Joint.Pin
end
