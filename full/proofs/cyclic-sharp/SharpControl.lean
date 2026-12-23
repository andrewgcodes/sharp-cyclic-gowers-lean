import SharpControlFinite
import SharpControlRational
import ControlPeriodTransfer

/-!
# Sharp cyclic transfer from prime tests on integer representatives

One absolute exponent handles both dimension and correlation. The
seminorm budget is chosen at each threshold before quantifying over N.
-/
noncomputable section
namespace Cyclic.Sharp
open scoped BigOperators ComplexConjugate NNReal
set_option autoImplicit false
namespace Transfer
variable {n C : ℕ} {δ : ℝ}

def exponent (C : ℕ) := 432*(C+1)

lemma dim_scale {t : ℝ} (ht : 1 ≤ t) (hn : (n:ℝ) ≤ t*12) (C : ℕ) :
    ((1+3*(C*n^2):ℕ):ℝ) ≤ exponent C * t^2 := by
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg n) hn 2
  have hh := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) C)
  unfold exponent
  push_cast
  linarith [one_le_pow₀ (n := 2) ht]

lemma corr_scale (hδ : 0 < δ) (hu : δ ≤ 1) (he : (δ/2)^12 ≤ eps n) (C : ℕ) :
    (δ/2)^exponent C ≤ eps (n*(C+1)) := by
  have hn : 12*(C+1) ≤ exponent C := by unfold exponent; omega
  apply le_trans (pow_le_pow_of_le_one (by positivity) (by linarith : δ/2 ≤ 1) hn)
  unfold eps
  rw [pow_mul,pow_mul (2:ℝ),← one_pow (C+1) (M := ℝ),← div_pow]
  exact pow_le_pow_left₀ (by positivity) he _

/-- The two order-independent parameters supplying the dyadic estimate. -/
lemma parameters (h : ∀ n : ℕ, 2 ≤ n → ∃ (L : ℝ) (P : ℕ), 0 ≤ L ∧
    PrimeAt (C*n^2) L P (eps n) (eps (C*n))) (δ : ℝ) :
    ∃ (n : ℕ) (L : ℝ), 0 ≤ L ∧ (0 < δ → δ ≤ 1 →
      ∃ P, PrimeAt (C*n^2) L P (eps n) (eps (C*n)) ∧ eps n ≤ δ/1024 ∧
        ((1+3*(C*n^2):ℕ):ℝ) ≤ exponent C * (Real.logb 2 (2/δ))^2 ∧
        (δ/2)^exponent C ≤ eps (n*(C+1))) := by
  by_cases ht : 0 < δ ∧ δ ≤ 1
  · obtain ⟨h1,n,hn,hle,hd,hc⟩ := Control.Period.choose_scale ht.1 ht.2
    obtain ⟨L,P,hl,hP⟩ := h n hn
    exact ⟨n,L,hl,fun _ _ => ⟨P,hP,hd,dim_scale h1 hle C,corr_scale ht.1 ht.2 hc C⟩⟩
  exact ⟨0,0,le_rfl,fun hδ hu => (ht ⟨hδ,hu⟩).elim⟩
end Transfer

/-- Sharp cyclic dimension in the compact Lie model, with the correct
conjugated pairing and a seminorm bound independent of group order. -/
theorem upper_of_prime (hprime : Transfer.Prime) :
    ∃ (C : ℕ) (B : ℝ → ℝ), 1 ≤ C ∧ (∀ δ, 1 ≤ B δ) ∧
      ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ f : ZMod N → ℂ,
        (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U 4 f →
        ∃ d : ℕ, (d:ℝ) ≤ C * (Real.logb 2 (2/δ))^2 ∧
          ∃ G : Coord.Model d, G.Realized ∧ ∃ g : G.Point, g^N ∈ G.lattice ∧
            ∃ F : G.Space → ℂ, ∃ L : ℝ≥0, (L:ℝ) ≤ B δ ∧ (∀ x, ‖F x‖ ≤ 1) ∧
              LipschitzWith L F ∧ G.WordLipschitz L F ∧
              (δ/2)^C ≤ ‖𝔼 x, f x * conj (F (QuotientGroup.mk (g ^ x.val)))‖ := by
  obtain ⟨C,hC⟩ := hprime
  choose n L hl hs using Transfer.parameters (C := C) hC
  refine ⟨Transfer.exponent C,fun δ => Transfer.cost (C*(n δ)^2) (L δ),
    by unfold Transfer.exponent;omega,fun _ => Transfer.cost_one _ _,?_⟩
  intro N _ δ hδ hu f hf h4
  obtain ⟨P,hP,hd,he,hc⟩ := hs δ hδ hu
  obtain ⟨g,hg,hcorr⟩ := Transfer.dyadic hP (hl δ) hd hf h4
  obtain ⟨d,hD,h⟩ := hg.realize (zero_le_one.trans (Transfer.cost_one _ _)) (hc.trans hcorr)
  exact ⟨d,(Nat.cast_le.mpr hD).trans he,h⟩

/-- The version whose only input is the finite family with geometric
integer-curve realizations. -/
theorem upper_of_finite (h : Transfer.FinitePrime) :
    ∃ (C : ℕ) (B : ℝ → ℝ), 1 ≤ C ∧ (∀ δ, 1 ≤ B δ) ∧
      ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ f : ZMod N → ℂ,
        (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U 4 f →
        ∃ d : ℕ, (d:ℝ) ≤ C * (Real.logb 2 (2/δ))^2 ∧
          ∃ G : Coord.Model d, G.Realized ∧ ∃ g : G.Point, g^N ∈ G.lattice ∧
            ∃ F : G.Space → ℂ, ∃ L : ℝ≥0, (L:ℝ) ≤ B δ ∧ (∀ x, ‖F x‖ ≤ 1) ∧
              LipschitzWith L F ∧ G.WordLipschitz L F ∧
              (δ/2)^C ≤ ‖𝔼 x, f x * conj (F (QuotientGroup.mk (g ^ x.val)))‖ :=
  upper_of_prime (Transfer.prime_of_finite h)

#print axioms Transfer.parameters
#print axioms upper_of_prime
#print axioms upper_of_finite
end Cyclic.Sharp
