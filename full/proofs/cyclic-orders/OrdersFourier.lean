import OrdersScale
import OrdersTorus

/-! Uniform rational concentration of the actual Fourier coefficients.
The second statement retains all frequencies of a finite factor. -/
noncomputable section
namespace Cyclic.Orders
open MeasureTheory Module Sharp Toral
open scoped Classical Toral.FiniteFactor
set_option autoImplicit false

theorem torus_rank (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {d : ℕ} (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ f : Torus d → ℂ, AEStronglyMeasurable f (haar d) →
      (∀ᵐ x ∂haar d, ‖f x‖ ≤ 1) → δ ≤ torusU s f →
      ∃ W : Submodule ℚ (VecQ d), (finrank ℚ W:ℝ) ≤ C * Real.logb 2 (2/δ)^C ∧
        (δ/2)^C ≤ rationalMass f W := by
  obtain ⟨a,ha,H⟩ := dyadic s hs
  obtain ⟨C,hC,h⟩ := scale a (2^s) ha (Nat.one_le_iff_ne_zero.mpr (by positivity))
  refine ⟨C,hC,?_⟩
  intro d δ hδ hd f hm hb hu
  obtain ⟨n,hn,hl,hr,hp⟩ := h δ hδ hd
  obtain ⟨g,hg,hb',he⟩ := unit_representative hm hb
  obtain ⟨he₁,he₂⟩ := Assembly.ae_same he s
  rw [he₁] at hu
  have hf : eps n ≤ ‖avg (haar d) s g‖ :=
    hl.trans ((pow_le_pow_left₀ hδ.le hu (2^s)).trans_eq (Assembly.power_haar _ _))
  obtain ⟨W,h₁,h₂⟩ := H hn g hg hb' hf
  refine ⟨W,(Nat.cast_le.mpr h₁).trans hr,?_⟩
  unfold rationalMass
  rw [he₂]
  exact hp.trans h₂

theorem torus_product (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {d : ℕ} {B : Type} [AddCommGroup B] [Fintype B]
      [MeasurableSpace B] [MeasurableSingletonClass B] (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ f : Torus d × B → ℂ, AEStronglyMeasurable f ((haar d).prod (finiteHaar B)) →
      (∀ᵐ x ∂(haar d).prod (finiteHaar B), ‖f x‖ ≤ 1) →
      δ^(2^s:ℕ) ≤ ‖avg ((haar d).prod (finiteHaar B)) s f‖ →
      ∃ W : Submodule ℚ (VecQ d), (finrank ℚ W:ℝ) ≤ C * Real.logb 2 (2/δ)^C ∧
        (δ/2)^C ≤ ∫ y, rationalMass (fun x => f (x,y)) W ∂finiteHaar B := by
  obtain ⟨a,ha,H⟩ := dyadic_product s hs
  obtain ⟨C,hC,h⟩ := scale a (2^s) ha (Nat.one_le_iff_ne_zero.mpr (by positivity))
  refine ⟨C,hC,?_⟩
  intro d B _ _ _ _ δ hδ hd f hm hb hu
  obtain ⟨n,hn,hl,hr,hp⟩ := h δ hδ hd
  obtain ⟨g,hg,hb',he⟩ := unit_representative hm hb
  rw [avg_congr _ _ he] at hu
  obtain ⟨W,h₁,h₂⟩ := H hn g hg hb' (hl.trans hu)
  refine ⟨W,(Nat.cast_le.mpr h₁).trans hr,(hp.trans h₂).trans_eq ?_⟩
  have hs' : (fun x : B × Torus d => f x.swap) =ᵐ[(finiteHaar B).prod (haar d)]
      fun x => g x.swap :=
    (Measure.measurePreserving_swap (μ := finiteHaar B) (ν := haar d)).quasiMeasurePreserving.ae he
  apply integral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod hs'] with y hy
  have hfg : (fun x => f (x,y)) =ᵐ[haar d] fun x => g (x,y) := hy
  unfold rationalMass
  rw [(Assembly.ae_same hfg s).2]

#print axioms torus_rank
#print axioms torus_product
end Cyclic.Orders
end
