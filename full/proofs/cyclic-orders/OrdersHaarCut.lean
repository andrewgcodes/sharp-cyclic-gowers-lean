import OrdersHaarPromote
import OrdersHaarCenter
import OrdersPartnersSliceCut
import OrdersCoordCutPromotion

/-! The two rational cuts leave genuine central directions on the
quotient by the connected kernel of one promoted character. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Sharp (eps)
open Module
set_option autoImplicit false

def firstCost (R S : ℕ) := R+R*S + (R+R*S)*R + R
def centerCost (R S L : ℕ) := firstCost R S + L + firstCost R S*R

theorem cut_center (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n d R S : ℕ} {G : Model d} {δ : ℝ}, 2 ≤ n →
      G.step = k → G.SmallSecond R → HaarAt (k-1) (edgeCost k*n) S δ → 0 < δ →
      ∀ F : G.Readout, (∀ x, ‖F x‖ ≤ 1) → G.TopPure F → eps n ≤ ‖G.meanCube (k+1) F‖ →
      ∃ (e : ℕ) (Q : Model e), Q.step = k ∧ Q.NearCenter (centerCost R S (C*(3*n)^C)) ∧
        ∃ b : Q.Readout, (∀ x, ‖b x‖ ≤ 1) ∧ eps (3*n) ≤ ‖Q.meanCube (k+1) b‖ ∧
          ∀ {D : ℕ} {η : ℝ}, Q.Capture b D η → G.Capture F D η := by
  obtain ⟨C,hC,cut⟩ := Slice.cut_from_mode k hk
  refine ⟨C,hC,?_⟩
  intro n d R S G δ hn hs hv ih he F hf hp hh
  obtain ⟨hd,K,hK,hR,hc⟩ := hv
  obtain ⟨U,_,hu,hi,hU,hcomm⟩ := G.cut_promotion hK hc hR hd S
  obtain ⟨A⟩ := G.frame _ (G.promotion_central S)
  obtain ⟨χ,hχ⟩ := A.promote (by omega) hs ih he F hf hp hn hh
  obtain ⟨V,hv,hv',hv''⟩ := cut A χ F (by omega) hf hU hcomm hχ
  obtain ⟨J,_,hj,_,_,hJ⟩ := G.cut_second hU hi hv (A.ker_central χ) hv''
  have hcost : finrank ℚ (VecQ d ⧸ J) ≤ centerCost R S (C*(3*n)^C) :=
    hj.trans (Nat.add_le_add (hv'.trans (Nat.add_le_add_right hu _)) (Nat.mul_le_mul hu hd))
  obtain ⟨e,Q,hq,hV,b,hb,hm,hcap⟩ := Model.central_quotient
    (A.ker_ideal χ) hJ hcost (A.mode F χ) (A.action.mode_bound F hf χ)
    (A.mode_invariant F χ) hχ
  exact ⟨e,Q,hq.trans hs,hV,b,hb,hm,fun hb' => A.action.capture F χ (hcap hb')⟩

#print axioms cut_center
end Cyclic.Orders.Nil
end
