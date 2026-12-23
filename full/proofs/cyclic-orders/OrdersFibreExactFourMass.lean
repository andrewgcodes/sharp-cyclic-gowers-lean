import OrdersFibreExactFourSpectrum

/-! Evaluate a half-power at zero and use Parseval on its finite
frequency support. The denominator is bounded independently of p. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p d : ℕ}
namespace ProductKernel
variable [NeZero p] {U : Fin d → ZMod p} {m n b : ℕ}

def points (U : Fin d → ZMod p) (m : ℕ) :=
  (Fintype.piFinset (fun _ : Fin d => Icc (-(m:ℤ)) (m:ℤ))).image
    (fun c => ∑ i, c i • U i)

omit [NeZero p] in
lemma support.mem {ξ : ZMod p} (h : support U m ξ) : ξ ∈ points U m := by
  obtain ⟨c,hc,rfl⟩ := h
  refine mem_image.mpr ⟨c,Fintype.mem_piFinset.mpr fun i => ?_,rfl⟩
  have := hc i
  exact mem_Icc.mpr ⟨by omega,by omega⟩

omit [NeZero p] in
lemma card_points (U : Fin d → ZMod p) (m : ℕ) :
    (points U m).card ≤ (2*m+1)^d := by
  apply card_image_le.trans
  have hs : (Icc (-(m:ℤ)) (m:ℤ)).card = 2*m+1 := by rw [Int.card_Icc]; omega
  simp [Fintype.card_piFinset,hs]

lemma raw_zero (U : Fin d → ZMod p) (b : ℕ) : raw U b 0 = 1 := by
  simp [raw,base,factor]
  norm_num

lemma vanish (U : Fin d → ZMod p) (b : ℕ) (ξ : ZMod p) (h : ξ ∉ points U (b*d)) :
    hat (fun x => ↑(raw U b x)) ξ = 0 := by
  have he : ft (raw U b) (-ξ) = hat (fun x => ↑(raw U b x)) ξ := by
    simp only [ft,hat,chi_neg_left]
  by_contra hn
  have hh := ((raw_good U b).box (-ξ) (by rwa [he])).neg
  rw [neg_neg] at hh
  exact h hh.mem

def mass (U : Fin d → ZMod p) (b : ℕ) := 𝔼 x, (raw U b x)^2

theorem mass_lower (U : Fin d → ZMod p) (b : ℕ) :
    1 ≤ (2*(b:ℝ)*d+1)^d * mass U b := by
  let A := points U (b*d)
  let f := fun x => (↑(raw U b x) : ℂ)
  have he : ∑ a ∈ A, hat f a = 1 := by
    rw [sum_subset (subset_univ A) (fun i _ hi => vanish U b i hi)]
    simpa [f,raw_zero] using inversion f 0
  have h₁ : 1 ≤ ∑ a ∈ A, ‖hat f a‖ := by
    have h := norm_sum_le A (fun a => hat f a)
    rwa [he,norm_one] at h
  have h₂ := (pow_le_pow_left₀ zero_le_one h₁ 2).trans (Fourier.sqsum A _)
  rw [one_pow] at h₂
  have h₃ : (A.card:ℝ) ≤ (2*(b:ℝ)*d+1)^d := by
    rw [mul_assoc]; exact_mod_cast card_points U (b*d)
  have h₄ : (∑ a ∈ A, ‖hat f a‖^2) ≤ mass U b := by
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun _ _ _ => sq_nonneg _)).trans_eq
    rw [parseval]
    simp only [f,Complex.norm_real,Real.norm_eq_abs,sq_abs,mass]
  exact h₂.trans (mul_le_mul h₃ h₄ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

lemma mass_pos (U : Fin d → ZMod p) (b : ℕ) : 0 < mass U b :=
  pos_of_mul_pos_right (zero_lt_one.trans_le (mass_lower U b)) (by positivity)

def density (U : Fin d → ZMod p) (b : ℕ) (x : ZMod p) := raw U (b*2) x / mass U b

lemma density_mean (U : Fin d → ZMod p) (b : ℕ) : (𝔼 y, density U b y) = 1 := by
  simp only [density,raw,pow_mul,← expect_div]
  exact div_self (mass_pos U b).ne'

lemma density_ft (U : Fin d → ZMod p) (b : ℕ) (ξ : ZMod p) :
    ft (density U b) ξ = ft (raw U (b*2)) ξ / (mass U b:ℂ) := by
  rw [ft,ft,expect_div]
  refine expect_congr rfl fun x _ => ?_
  rw [density,Complex.ofReal_div,div_mul_eq_mul_div]

lemma density_good (U : Fin d → ZMod p) (b : ℕ) : Good U (b*2*d) (density U b) := by
  have hg := raw_good U (b*2)
  constructor
  · intro ξ
    obtain ⟨a,ha,he⟩ := hg.positive ξ
    exact ⟨a/mass U b,div_nonneg ha (mass_pos U b).le,by rw [density_ft,he,Complex.ofReal_div]⟩
  · intro ξ hξ
    exact hg.box ξ (fun h => hξ (by rw [density_ft,h,zero_div]))

#print axioms mass_lower
#print axioms density_good
end ProductKernel
end Cyclic.Orders.NearFour.Exact
end
