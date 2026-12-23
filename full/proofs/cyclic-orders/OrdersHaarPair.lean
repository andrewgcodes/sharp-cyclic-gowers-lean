import OrdersPeel
import OrdersHaarInduction
import OrdersGowersDual
import OrdersControlOperatorQuot
import OrdersNetworkPair
import OrdersShortPromotion

/-! Apply the lower-order theorem to a single marked function on
the paired space. The adjoint returns any test on the new quotient. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Sharp (eps)
open MeasureTheory Module
open scoped Classical ComplexConjugate
set_option autoImplicit false
variable {d k R n : ℕ} {G : Model d} {δ : ℝ}

def Model.SmallSecond (G : Model d) (R : ℕ) : Prop :=
  finrank ℚ (G.layerQ 2) ≤ R ∧
  ∃ K : Submodule ℚ (VecQ d), G.ideal K ∧ finrank ℚ (VecQ d ⧸ K) ≤ R ∧ G.CentralizesSecond K

namespace Pair

def probe (G : Model d) (a : Vec d) (F D : G.Readout) : (H G).Readout :=
  ⟨fun z => D (fst G z) * conj (F (G.leftAction a (snd G z))),
   (D.continuous.comp (fst_continuous G)).mul
    (F.continuous.comp ((G.continuous_leftAction a).comp (snd_continuous G))).star⟩

lemma probe_invariant (a : Vec d) (F D : G.Readout) (hp : G.TopPure F)
    (hd : ∀ z c, (∀ x, F (G.leftAction z x) = c * F x) → ‖c‖ = 1 →
      ∀ x, D (G.leftAction z x) = c * D x)
    (z : Vec (dim G)) (hz : (H G).level (H G).step z) (y : (H G).Space) :
    probe G a F D ((H G).leftAction z y) = probe G a F D y := by
  obtain ⟨x,hx,rfl⟩ := (top_iff G _).mp hz
  obtain ⟨c,hc,hf⟩ := hp x hx
  have he (y : G.Space) : G.leftAction a (G.leftAction x y) = G.leftAction x (G.leftAction a y) := by
    rw [← G.top_action_level hx,← G.top_action_level hx,G.topAction.commute]
  simp only [probe,ContinuousMap.coe_mk,fst_action,snd_action,diag_left,diag_right,
    he,hd x c hf hc,hf,map_mul]
  have hu : c * conj c = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hc]; norm_num
  linear_combination D (fst G y) * conj (F (G.leftAction a (snd G y))) * hu

theorem reduce (hk : 1 ≤ k) (hs : G.step = k)
    (ih : HaarAt (k-1) (n*2*2^k) R δ) (he : 0 < δ)
    (F : G.Readout) (hf : ∀ x, ‖F x‖ ≤ 1) (hp : G.TopPure F)
    (h : eps n ≤ ‖G.meanCube (k+1) F‖) :
    ∃ (e : ℕ) (Q : Model e), Q.step = k ∧ Q.SmallSecond R ∧
      ∃ b : Q.Readout, (∀ x, ‖b x‖ ≤ 1) ∧ δ^(2^(k+1)) ≤ ‖Q.meanCube (k+1) b‖ ∧
        ∀ {D : ℕ} {η : ℝ}, Q.Capture b D η → G.Capture F (D+R) η := by
  obtain ⟨D,hd,hd',ht⟩ := G.dual_exists (k+1) (by omega) F hf
  have hD : G.IsDual (k+1) F D := hd'
  obtain ⟨a,ha⟩ := marked G k F D hf hd
  have h₁ : eps (n*2*2^k) ≤ ‖(H G).meanCube k (probe G a F D)‖ := by
    rw [eps_pow,eps_pow]
    exact (pow_le_pow_left₀ (pow_nonneg (eps_pos _).le _)
      ((pow_le_pow_left₀ (eps_pos _).le h 2).trans (G.dual_lower _ hf hD)) _).trans ha
  have hu (z : (H G).Space) : ‖probe G a F D z‖ ≤ 1 := by
    simp only [probe,ContinuousMap.coe_mk,norm_mul,RCLike.norm_conj]
    exact mul_le_one₀ (hd _) (norm_nonneg _) (hf _)
  obtain ⟨L,hL,hR,Ψ,hΨ,hI,hη⟩ := ih.lower hk (H G) hs _ hu (probe_invariant a F D hp ht) h₁
  obtain ⟨e,Q,hq,hv,hK,g,b,hb,hmean,hpair,hcap⟩ :=
    operator_quotient G L hL a Ψ hΨ hI F hf hR
  refine ⟨e,Q,hq.trans hs,⟨hv,hK⟩,b,hb,?_,hcap⟩
  rw [← hmean]
  refine le_trans ?_ (G.dual_bound _ hf hD g)
  rw [G.pairing_flip,hpair]
  exact pow_le_pow_left₀ he.le hη _

#print axioms reduce
end Pair
end Cyclic.Orders.Nil
end
