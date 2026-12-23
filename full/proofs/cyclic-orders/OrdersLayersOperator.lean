import OrdersHaarPair
import OrdersLayersPull

/-! The marked paired function produces a large-norm output already
before quotienting. Its adjoint intersects any test ideal with the
diagonal kernel, adding the lower profile and joint tensor costs. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Module Sharp.Vertical
open Sharp (eps)
open scoped ComplexConjugate
set_option autoImplicit false
variable {d k j n B : ℕ} {G : Model d} {δ : ℝ} {D : ℕ → ℕ}

def Model.HasCentralizer (G : Model d) (R : ℕ) : Prop :=
  ∃ K : Submodule ℚ (VecQ d), finrank ℚ (VecQ d ⧸ K) ≤ R ∧ G.CentralizesSecond K

namespace Pair
theorem marked_operator (hk : 1 ≤ k) (hs : G.step = k)
    (ih : HaarAtExact (k-1) (n*2*2^k) D B δ) (he : 0 < δ)
    (F : G.Readout) (hf : ∀ x, ‖F x‖ ≤ 1) (hp : G.TopPure F)
    (h : eps n ≤ ‖G.meanCube (k+1) F‖) :
    ∃ L : Submodule ℚ (VecQ (dim G)), (H G).ideal L ∧ (H G).Profile L D ∧
      ∃ g : G.Readout, (∀ x, ‖g x‖ ≤ 1) ∧ G.invariantBy (N G L) g ∧
      δ^(2^(k+1)) ≤ ‖G.meanCube (k+1) g‖ ∧
      ∀ {E : ℕ → ℕ} {C : ℕ} {η : ℝ}, G.CaptureExact g E C η →
        G.CaptureExact F (fun i => E i + D i) (C+B) η := by
  obtain ⟨A,hA,hA',ht⟩ := G.dual_exists (k+1) (by omega) F hf
  have ha' : G.IsDual (k+1) F A := hA'
  obtain ⟨a,ha⟩ := marked G k F A hf hA
  have h₁ : eps (n*2*2^k) ≤ ‖(H G).meanCube k (probe G a F A)‖ := by
    rw [eps_pow,eps_pow]
    exact (pow_le_pow_left₀ (pow_nonneg (eps_pos _).le _)
      ((pow_le_pow_left₀ (eps_pos _).le h 2).trans (G.dual_lower _ hf ha')) _).trans ha
  have hu (z : (H G).Space) : ‖probe G a F A z‖ ≤ 1 := by
    simp only [probe,ContinuousMap.coe_mk,norm_mul,RCLike.norm_conj]
    exact mul_le_one₀ (hA _) (norm_nonneg _) (hf _)
  obtain ⟨L,hL,hD,hB,Ψ,hΨ,hI,hη⟩ :=
    ih.lower hk (H G) hs _ hu (probe_invariant a F A hp ht) h₁
  obtain ⟨g,hg,hn,hpair,hback⟩ := operator G L hL a Ψ hΨ hI F hf
  refine ⟨L,hL,hD,g,hg,hn,?_,?_⟩
  · refine le_trans ?_ (G.dual_bound _ hf ha' g)
    rw [G.pairing_flip,hpair]
    exact pow_le_pow_left₀ he.le hη _
  intro E C η hh
  obtain ⟨W,hW,hE,hC,T,hT,hi,hm⟩ := hh
  obtain ⟨S,hS,hj,hp'⟩ := hback W hW T hT hi
  have hc : G.JointCost (K G L) B := by
    rw [K,diagQ_eq]
    exact hB.pull _ ((diag G).logQ_bracket _)
  exact ⟨_,hW.inf (K_ideal G L hL),hE.inf (profile_K G hD),hC.inf hc,
    S,hS,hj,hm.trans_eq (congrArg norm hp')⟩

theorem partial_quotient (hk : 1 ≤ k) (hj : 2 ≤ j) (hs : G.step = k)
    (ih : HaarAtExact (k-1) (n*2*2^k) D B δ) (he : 0 < δ)
    (F : G.Readout) (hf : ∀ x, ‖F x‖ ≤ 1) (hp : G.TopPure F)
    (h : eps n ≤ ‖G.meanCube (k+1) F‖) :
    ∃ (e : ℕ) (Q : Model e), Q.step = k ∧
      (∃ (π : G.Hom Q) (hπ : Model.Strict π), (π.logQ hπ.cont).ker ≤ G.layerQ j) ∧
      finrank ℚ (Q.layerQ j) ≤ D (j-1) ∧ (j = 2 → Q.HasCentralizer (D 1)) ∧
      ∃ b : Q.Readout, (∀ x, ‖b x‖ ≤ 1) ∧ δ^(2^(k+1)) ≤ ‖Q.meanCube (k+1) b‖ ∧
        ∀ {E : ℕ → ℕ} {C : ℕ} {η : ℝ}, Q.CaptureExact b E C η →
          G.CaptureExact F (fun i => E i + D i) (C+B) η := by
  obtain ⟨L,hL,hD,g,hg,hn,hm,back⟩ := marked_operator hk hs ih he F hf hp h
  let W := N G L ⊓ G.layerQ j
  have hi : G.invariantBy W g := fun x hx => hn x (realSpace_mono inf_le_left hx)
  obtain ⟨e,Q,hq,_,π,hπ,hker,b,hb⟩ := G.factor_readout W
    ((N_ideal G L hL).inf (G.layerQ_ideal j)) g hi
  refine ⟨e,Q,hq.trans hs,⟨π,hπ,by rw [π.ker_logQ_eq hπ.cont hker]; exact inf_le_right⟩,
    ?_,?_,b,?_,?_,fun hh => back (hπ.pull_exact hb hh)⟩
  · have hd := hπ.layerQ_dim hker j
    rw [inf_eq_left.mpr (show W ≤ G.layerQ j from inf_le_right)] at hd
    have hn' := profile_N G hD (j-1) (by omega)
    rw [show j-1+1 = j by omega] at hn'
    have hl := layer_dim_eq (G.layerQ j) (N G L)
    unfold W at hd
    omega
  · intro hj'
    have hw : W = N G L := inf_eq_left.mpr (by rw [hj']; exact N_le G L)
    rw [hw] at hker
    exact ⟨_,(hπ.codim_map_le _).trans (profile_K G hD).total,
      quotient_commute G L hπ hker hL⟩
  · intro y
    obtain ⟨x,rfl⟩ := hπ.onto_induced y
    rw [hb]
    exact hg _
  · rw [← hπ.meanCube_pull _ _ b.continuous.measurable,
      show b ∘ hπ.induced = (g : G.Space → ℂ) from funext hb]
    exact hm

#print axioms marked_operator
#print axioms partial_quotient
end Pair
end Cyclic.Orders.Nil
end
