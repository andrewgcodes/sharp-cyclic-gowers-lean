import SharpControlHaarMoment

/-!
# A bounded test from projected coefficient energy

If the projection has energy η, a finite band retains at least η/2.
The synthesis on this band has correlation equal to its energy E.
Dividing it by two and projecting to the unit disk loses at most E/4,
so the final measurable test retains at least η/8.
-/
noncomputable section
namespace Cyclic.Sharp.Vertical.Packet.Flat
open Coord MeasureTheory Finset Filter
open scoped Classical Matrix ComplexConjugate
set_option autoImplicit false
variable {d N s D n : ℕ} {G : Model d} {χ : Z (count G 3)} {f : Regular.Readout G}
  {U : Split (M G χ)} {p : Packet G f χ U N} {i : Primitive (count G 1) s}
  (h : p.Flat i) (S : Finset (MidFreq G)) {η : ℝ}

def bounded (x : G.Space) : ℂ := Coord.clip (h.write S x / 2)

lemma bounded_meas : Measurable (h.bounded S) :=
  Assembly.clip_continuous.measurable.comp ((h.write_meas S).div_const _)

lemma bounded_unit (x : G.Space) : ‖h.bounded S x‖ ≤ 1 := Coord.norm_clip _

lemma bounded_fixed : Transfer.constantAlong G (p.kernelAt i.K) (h.bounded S) :=
  fun g k hk => congrArg (fun z => Coord.clip (z/2)) (h.write_fixed S g k hk)

lemma error (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖(p.bandEnergy i S : ℂ)/2 - ∫ x, f x * conj (h.bounded S x) ∂G.haar‖ ≤
      p.bandEnergy i S / 4 := by
  have he : (∫ x, f x * conj (h.write S x / 2) ∂G.haar) = (p.bandEnergy i S:ℂ)/2 := by
    simp only [map_div₀,map_ofNat,← mul_div_assoc,integral_div,h.haar_pairing S hf]
  have h1 : Integrable (fun x => f x * conj (h.write S x/2)) G.haar := by
    simp only [map_div₀,map_ofNat,← mul_div_assoc]
    exact (h.pairing_integrable S hf).div_const 2
  have h2 := Transfer.pair_integrable (ν := G.haar) f.continuous.measurable hf
    (h.bounded_meas S) (h.bounded_unit S)
  rw [← he,← integral_sub h1 h2,← h.haar_square S hf,← integral_div]
  refine norm_integral_le_of_norm_le ((h.square_integrable S hf).div_const 4) ?_
  filter_upwards with x
  change ‖f x * conj (h.write S x / 2) - f x * conj (h.bounded S x)‖ ≤ _
  rw [← mul_sub,← map_sub,norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf x)).trans (Readout.clip_error _)

lemma correlation (hf : ∀ x, ‖f x‖ ≤ 1) :
    p.bandEnergy i S / 4 ≤ ‖∫ x, f x * conj (h.bounded S x) ∂G.haar‖ := by
  have h0 : 0 ≤ p.bandEnergy i S := integral_nonneg fun _ => sq_nonneg _
  have he := (norm_sub_norm_le _ _).trans (h.error S hf)
  rw [norm_div,Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg h0] at he
  linarith

include h

theorem projected_test (hf : ∀ x, ‖f x‖ ≤ 1) (hη : 0 < η)
    (he : η ≤ p.projectedEnergy i) :
    ∃ J : G.Space → ℂ, Measurable J ∧ (∀ x, ‖J x‖ ≤ 1) ∧
      Transfer.constantAlong G (p.kernelAt i.K) J ∧
      η/8 ≤ ‖∫ x, f x * conj (J x) ∂G.haar‖ := by
  obtain ⟨S,hs⟩ := p.trunc_half i hη he
  exact ⟨_,h.bounded_meas S,h.bounded_unit S,h.bounded_fixed S,
    le_trans (by linarith : η/8 ≤ p.bandEnergy i S / 4) (h.correlation S hf)⟩

theorem projected_haar (hf : ∀ x, ‖f x‖ ≤ 1) (hd : Nil.codim i.K ≤ D)
    (hη : 0 < η) (he : η ≤ p.projectedEnergy i) :
    ∃ Ψ : Regular.Readout G, (∀ x, ‖Ψ x‖ ≤ 1) ∧
      (Regular.observe G Ψ).Cover (8*(N+1)^2 + 3*D) ∧
      η/32 ≤ ‖Regular.pointPair G f Ψ‖ := by
  obtain ⟨J,hJ,hb,hk,hc⟩ := h.projected_test hf hη he
  obtain ⟨Ψ,h1,h2,h3⟩ := p.haar_test h.passive hd h.middle h.top hf
    (by positivity : 0 < η/8) J hJ hb hk hc
  exact ⟨Ψ,h1,h2,by linarith⟩

theorem projected_eps (hf : ∀ x, ‖f x‖ ≤ 1) (hd : Nil.codim i.K ≤ D)
    (he : eps n ≤ p.projectedEnergy i) :
    ∃ Ψ : Regular.Readout G, (∀ x, ‖Ψ x‖ ≤ 1) ∧
      (Regular.observe G Ψ).Cover (8*(N+1)^2 + 3*D) ∧
      eps (n+5) ≤ ‖Regular.pointPair G f Ψ‖ := by
  have h' : eps (n+5) = eps n / 32 := by rw [eps,eps,pow_add,div_div];norm_num
  rw [h']
  exact h.projected_haar hf hd (by unfold eps;positivity) he

#print axioms bounded_fixed
#print axioms error
#print axioms projected_test
#print axioms projected_haar
#print axioms projected_eps
end Cyclic.Sharp.Vertical.Packet.Flat
