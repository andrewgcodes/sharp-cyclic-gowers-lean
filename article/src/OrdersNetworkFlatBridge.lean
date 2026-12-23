import OrdersNetworkFlatProduct
import OrdersPartnersFlatDefs

/-! For a fixed marked amplitude, the same exceptional set controls
every rational frequency space. A good sample may therefore be chosen
before the frequency space is known. -/

noncomputable section
namespace Cyclic.Orders.Nil.Flat
open MeasureTheory Finset Module
open Sharp (Torus Z eps haar rationalMass)
open scoped Classical BigOperators
set_option autoImplicit false
variable {s d r M n : ℕ} {G : Model d} {N : Submodule ℚ (VecQ d)}
variable (A : Frame G N r) (F : G.Readout)

def observed (M : ℕ) [NeZero M] (p : Vec d × Vec d) (q : Vertex s → G.Space) :=
  Toral.mixed (productLaw r M) s (test A F p q)

def totalMass (W : Submodule ℚ (VecQ r)) :=
  ∫ x, rationalMass (fun z => F (A.action.act z x)) W ∂G.haar

def sampledMass (M : ℕ) [NeZero M] (p : Vec d × Vec d) (q : Vertex s → G.Space)
    (W : Submodule ℚ (VecQ r)) :=
  𝔼 y : ZMod M, rationalMass (fun z => test A F p q ∅ (z,y)) W

lemma sampled_le (M : ℕ) [NeZero M] (p : Vec d × Vec d) (q : Vertex s → G.Space)
    (W : Submodule ℚ (VecQ r)) :
    sampledMass A F M p q W ≤ 𝔼 y : ZMod M, rationalMass
      (fun z => F (A.action.act z (G.leftAction (p.1 + (y.val:ℝ) • p.2) (q ∅)))) W := by
  unfold sampledMass
  apply expect_le_expect
  intro y _
  exact mask_le W (fun z => F (A.action.act z (G.leftAction (p.1 + (y.val:ℝ) • p.2) (q ∅))))
    (4*y.val < M)

lemma sampler (s : ℕ) (hf : ∀ x, ‖F x‖ ≤ 1) {ε ρ : ℝ} (he : 0 < ε) (hp : 0 ≤ ρ)
    (hl : ∀ (M : ℕ) [NeZero M] (p : Vec d × Vec d),
      ρ + ε < ‖∫ q, observed A F M p q ∂G.haarCubes s‖) :
    ∃ (M : ℕ) (_ : NeZero M) (p : Vec d × Vec d) (q : Vertex s → G.Space),
      ρ ≤ ‖observed A F M p q‖ ∧
      ∀ W, sampledMass A F M p q W ≤ totalMass A F W + ε := by
  obtain ⟨M,hM,H⟩ := G.sample_mass (Function.uncurry fun z y => F (A.action.act z y))
    (F.continuous.comp A.action.cont) (fun _ => hf _) he
  let _ : NeZero M := ⟨hM.ne'⟩
  obtain ⟨B,hB,hb,hgood⟩ := H M le_rfl
  let ν := (cellMeasure d).prod (cellMeasure d)
  let bad := fun z : (Vertex s → G.Space) × Vec d × Vec d => B (z.1 ∅,z.2)
  have hm : MeasurableSet {z | bad z} :=
    (((measurable_pi_apply (∅ : Vertex s)).comp measurable_fst).prodMk measurable_snd) hB
  obtain ⟨p,q,hq,ht⟩ := choose_good (G.haarCubes s) ν bad hm (fun q => hb (q ∅)) hp
    (observed A F M) (fun p q => mixed_bound (test_bound A F p q hf)) (hl M)
  exact ⟨M,inferInstance,p,q,ht,fun W => (sampled_le A F M p q W).trans (hgood _ _ hq W)⟩

theorem capture_of_integral (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n d r : ℕ} {G : Model d} {N : Submodule ℚ (VecQ d)}
      (A : Frame G N r) (F : G.Readout), 2 ≤ n → (∀ x, ‖F x‖ ≤ 1) →
      (∀ (M : ℕ) [NeZero M] (p : Vec d × Vec d),
        eps (2*2^s) * eps n ≤ ‖∫ q, observed A F M p q ∂G.haarCubes s‖) →
      G.Capture F (finrank ℚ (VecQ d ⧸ N)+C*n^C) (eps (C*n)) := by
  obtain ⟨c,hc,H⟩ := marked_mass s hs
  obtain ⟨b,C,hC,sc⟩ := choose_scale s c hc
  refine ⟨C,hC,?_⟩
  intro n d r G N A F hn hf hl
  obtain ⟨hm,hw,hr,hδ⟩ := sc n hn
  obtain ⟨M,hM,p,q,hq,hsam⟩ := sampler A F s hf (eps_pos (C*n)) (eps_pos (b*n)).le
    (fun M _ p => hw.trans_le (hl M p))
  obtain ⟨W,hW,hcap⟩ := H hm (test A F p q (M := M)) (test_measurable A F p q)
    (test_bound A F p q hf) hq
  refine A.capture_mass F hf W (hW.trans hr) ?_
  exact le_of_add_le_add_right ((hδ.trans hcap).trans (hsam W))

#print axioms sampler
#print axioms capture_of_integral
end Cyclic.Orders.Nil.Flat
end
