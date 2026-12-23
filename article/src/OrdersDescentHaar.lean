import OrdersDescentHaarApprox
import OrdersHaar
import OrdersScale

/-! Haar compression with a continuous invariant witness for essentially
bounded measurable functions, first dyadically and then at any density. -/
noncomputable section
namespace Cyclic.Orders.Nil
open MeasureTheory Filter
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {d k n D : ℕ} {G : Model d} {f : G.Space → ℂ}

theorem Model.pairing_stable (hf : AEStronglyMeasurable f G.haar)
    (hb : ∀ᵐ x ∂G.haar, ‖f x‖ ≤ 1) (F J : G.Readout) (hu : ∀ x, ‖J x‖ ≤ 1) :
    ‖G.pairing F J - G.pairing f J‖ ≤ ∫ x, ‖f x - F x‖ ∂G.haar := by
  have hfi := Integrable.of_bound hf 1 hb
  have hF : Integrable (fun x => F x) G.haar :=
    F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hp {g : G.Space → ℂ} (hg : Integrable g G.haar) :
      Integrable (fun x => g x * conj (J x)) G.haar :=
    hg.mul_bdd (c := 1) (Complex.continuous_conj.comp J.continuous).aestronglyMeasurable
      (Eventually.of_forall fun x => (Complex.norm_conj _).le.trans (hu x))
  rw [pairing,pairing,← integral_sub (hp hF) (hp hfi)]
  refine norm_integral_le_of_norm_le (hfi.sub hF).norm ?_
  filter_upwards with x
  simp only [← sub_mul,norm_mul,Complex.norm_conj,norm_sub_rev (F x)]
  exact mul_le_of_le_one_right (norm_nonneg _) (hu x)

lemma haar_approx_capture {l : ℕ} (h : HaarAt k (n+1) D (eps l)) (hs : G.step = k)
    (hf : AEStronglyMeasurable f G.haar) (hb : ∀ᵐ x ∂G.haar, ‖f x‖ ≤ 1)
    (he : eps n ≤ ‖G.meanCube (k+1) f‖) : G.Capture f D (eps (l+1)) := by
  let η := min (eps (n+1) / (2:ℝ)^(k+1)) (eps (l+1))
  have hη : 0 < η := lt_min (div_pos (eps_pos _) (by positivity)) (eps_pos _)
  obtain ⟨F,hF,hd,hu⟩ := G.approx_meanCube (k+1) hf hb hη
  have h₁ : eps (n+1) ≤ ‖G.meanCube (k+1) F‖ := by
    have ha := hu.trans ((le_div_iff₀' (by positivity)).mp (min_le_left _ _))
    have hs' : eps (n+1) = eps n/2 := by rw [eps,eps,pow_succ,div_div]
    linarith only [he,ha,hs',norm_sub_norm_le (G.meanCube (k+1) f) (G.meanCube (k+1) F)]
  obtain ⟨W,hW,hD,J,hJ,hI,hp⟩ := h G hs F hF h₁
  refine ⟨W,hW,hD,J,hJ,hI,?_⟩
  have hd' := (Model.pairing_stable hf hb F J hJ).trans (hd.trans (min_le_right _ _))
  have hs' : eps (l+1) = eps l/2 := by rw [eps,eps,pow_succ,div_div]
  linarith only [hp,hd',hs',norm_sub_norm_le (G.pairing F J) (G.pairing f J)]

theorem haar_measurable_dyadic (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n d : ℕ}, 2 ≤ n → ∀ G : Model d, G.step = k →
      ∀ f : G.Space → ℂ, AEStronglyMeasurable f G.haar → (∀ᵐ x ∂G.haar, ‖f x‖ ≤ 1) →
        eps n ≤ ‖G.meanCube (k+1) f‖ → G.Capture f (C*n^C) (eps (C*n)) := by
  obtain ⟨c,hc,H⟩ := haar_bound k hk
  let b := c * 2^c + (2*c+1)
  refine ⟨b, by unfold b; omega, ?_⟩
  intro n d hn G hs f hf hb he
  have h := haar_approx_capture (H (n := n+1) (by omega)) hs hf hb he
  apply h.mono
  · calc
      c*(n+1)^c ≤ c*(2*n)^c := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = (c * 2^c) * n^c := by rw [mul_pow,mul_assoc]
      _ ≤ b*n^b := Nat.mul_le_mul (Nat.le_add_right _ _)
        (Nat.pow_le_pow_right (by omega) (by unfold b; omega))
  · apply eps_le
    have hw : (2*c+1)*n ≤ b*n := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
    nlinarith only [hw,hn,Nat.mul_le_mul_left c hn]

theorem haar_measurable (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {d : ℕ} (G : Model d), G.step = k →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ f : G.Space → ℂ,
      AEStronglyMeasurable f G.haar → (∀ᵐ x ∂G.haar, ‖f x‖ ≤ 1) →
      δ^(2^(k+1):ℕ) ≤ ‖G.meanCube (k+1) f‖ →
      ∃ D : ℕ, (D:ℝ) ≤ C * Real.logb 2 (2/δ)^C ∧ G.Capture f D ((δ/2)^C) := by
  obtain ⟨c,hc,H⟩ := haar_measurable_dyadic k hk
  obtain ⟨C,hC,hS⟩ := Orders.scale c (2^(k+1)) hc (Nat.one_le_pow _ _ (by decide))
  refine ⟨C,hC,?_⟩
  intro d G hs δ hδ hu f hf hb h
  obtain ⟨n,hn,he,hd,hl⟩ := hS δ hδ hu
  exact ⟨_,hd,(H hn G hs f hf hb (he.trans h)).mono le_rfl hl⟩

#print axioms Model.pairing_stable
#print axioms haar_measurable_dyadic
#print axioms haar_measurable
end Cyclic.Orders.Nil
end
