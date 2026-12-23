import OrdersDropExactFourSelect
import U3LinkThin

noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset U3Network Denom.Exact
open Cube (len pr)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false
namespace Fresh
open Law

variable {p a C n d m j : ℕ} [NeZero p]
  {A : Finset (Plane p)} {P : Fin d → ZMod p} {X Y Z : Law (Plane p)}


lemma spec_copy (X Z : Law (Plane p)) {t : ℕ} (ht : 1 ≤ t) :
    spectrum (copies (X.conv Z) t) ⊆ spectrum Z := by
  intro θ hθ
  have h := (mem_filter.mp hθ).2
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [copies_add,copies_one,coeff_conv,coeff_conv,norm_mul,norm_mul] at h
  exact mem_filter.mpr ⟨mem_univ _,h.trans
    ((mul_le_of_le_one_right (by positivity) (coeff_bound _ _)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (coeff_bound _ _)))⟩

def keep (C : ℕ) := 4000*C+4

lemma Opt.transfer (h : Opt A Z X Y) (hz : Noise a C n d A P Z)
    (ha : A.Nonempty) (hn : 2 ≤ n) {R : Plane p → Prop} (hR : 1/2 ≤ X.probability R) :
    ∃ S ⊆ A, len A/2^(keep C*n) ≤ len S ∧ ∀ x ∈ S, R x := by
  obtain ⟨S,hS,hs,he⟩ := h.1.transfer ha hR
  refine ⟨S,hS,le_trans ?_ hs,he⟩
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (Cube.len_nonneg _)
  rw [← Real.exp_log (show 0 < (2:ℝ)^(keep C*n) by positivity),← Real.exp_neg,
    Real.exp_le_exp,Real.log_pow]
  have h₁ := (h.start hz ha).1
  have h₂ : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h₃ := mul_le_mul_of_nonneg_left log_bounds.1 (Nat.cast_nonneg (α:=ℝ) (keep C*n))
  unfold keep at h₃ ⊢
  push_cast at h₁ h₃ ⊢
  linarith only [h₁,h₂,h₃,log_bounds.2]

end Fresh

structure Band {p d : ℕ} [NeZero p] (a k h n : ℕ) (A : Finset (Plane p))
    (P : Fin d → ZMod p) where
  S : Finset (Plane p)
  sub : S ⊆ A
  mass : len A/2^(k*n) ≤ len S
  Ω : Finset (Plane p)
  large : (p:ℝ)^2 / (len A * 2^(h*n*(n+d))) ≤ len Ω
  arc : ∀ θ ∈ Ω, ∀ x ∈ S, ∀ y ∈ S, ‖chi θ (x-y) - 1‖ ≤ 1/32
  vert : ∀ θ ∈ Ω, ∀ i, |((U3.Lifts.dot θ (0,P i)).valMinAbs:ℝ)| ≤
    p/(16*(d+1:ℝ)*2^(a*n))

namespace Fresh
variable {p a C n d m j : ℕ} [NeZero p]
  {A : Finset (Plane p)} {P : Fin d → ZMod p} {X Y Z : Law (Plane p)}


theorem band (ha : A.Nonempty) (hn : 2 ≤ n) (hd : d ≤ a*n^2)
    (hz : Noise a C n d A P Z) : Nonempty (Band a (keep C) (bits a C) n A P) := by
  obtain ⟨X,Y,h⟩ := optimum ha Z
  obtain ⟨t,ht,hu,hg,he⟩ := h.select hz ha hn hd
  obtain ⟨R,hR,_,hc⟩ := selected X _ hg
  obtain ⟨S,hS,hs,hr⟩ := h.transfer hz ha hn hR
  refine ⟨⟨S,hS,hs,spectrum (copies (X.conv Z) t),?_,?_,?_⟩⟩
  · refine le_trans ?_ (spectrum_size (X.conv Z) ha ht he)
    have := Cube.len_pos ha
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hu) this.le)
  · exact fun _ hθ x hx y hy => short_phase _ hθ (hc x y (hr x hx) (hr y hy))
  · exact fun θ hθ => hz.phase θ (spec_copy X Z (by omega : 1 ≤ t) hθ)

#print axioms band
end Fresh
end Cyclic.Orders.NearFour.Exact
end
