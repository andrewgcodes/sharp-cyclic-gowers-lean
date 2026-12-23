import OrdersCoordCut
import OrdersShortPromotion

/-! The two applications of the rational cut. The first is stated for
the subspace selected by promotion. The second retains transversality
and produces central directions modulo a chosen central subspace. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open Cyclic.Sharp.Vertical Module Finset
open scoped Classical
set_option autoImplicit false
variable {d e : ℕ} (G : Model d)

variable {S R : ℕ} {K U V W : Submodule ℚ (VecQ d)}

theorem CentralizesSecond.restrict {G : Model d} (h : G.CentralizesSecond K) (hle : U ≤ K) :
    G.CentralizesSecond U := fun x y hx hy => h x y (realSpace_mono hle hx) hy

theorem cut_promotion (hK : G.ideal K) (hc : G.CentralizesSecond K)
    (hk : finrank ℚ (VecQ d ⧸ K) ≤ R) (hv : finrank ℚ (G.layerQ 2) ≤ R) (S : ℕ) :
    ∃ U ≤ K, finrank ℚ (VecQ d ⧸ U) ≤ R+R*S + (R+R*S)*R + R ∧
      U ⊓ G.layerQ 2 = ⊥ ∧ G.CentralizesSecond U ∧
      ∀ x y, G.log x ∈ realSpace U → G.log (G.comm x y) ∈ realSpace (G.promotionSpace S) := by
  obtain ⟨A,_,_,_,_,hT,hTK⟩ := G.promotion_cut hK hc hk hv S
  have hTT : G.CommInto (K ⊓ A.inf id) (K ⊓ A.inf id) (G.promotionSpace S) :=
    fun x y hx hy => hTK x y hx (realSpace_mono inf_le_left hy)
  obtain ⟨U,hU,hd,hi,ha⟩ := G.cut_horizontal hT hv (G.promotion_central S) hTT
  have hUK : U ≤ K := hU.trans inf_le_left
  exact ⟨U,hUK,hd,hi,hc.restrict hUK,ha⟩

theorem cut_second (hc : G.CentralizesSecond U) (hi : U ⊓ G.layerQ 2 = ⊥)
    (hV : V ≤ U) (hW : G.Central W) (hVU : G.CommInto V U W) :
    ∃ J ≤ V, finrank ℚ (VecQ d ⧸ J) ≤ finrank ℚ (VecQ d ⧸ V) +
        finrank ℚ (VecQ d ⧸ U) * finrank ℚ (G.layerQ 2) ∧
      J ⊓ G.layerQ 2 = ⊥ ∧ G.CentralizesSecond J ∧
      ∀ x y, G.log x ∈ realSpace J → G.log (G.comm x y) ∈ realSpace W := by
  obtain ⟨J,hJ,hd,hm⟩ := G.cut_comm hW.ideal hVU
  have hJU := hJ.trans hV
  exact ⟨J,hJ,hd,bot_unique ((inf_le_inf_right _ hJU).trans hi.le),hc.restrict hJU,hm⟩

#print axioms cut_promotion
#print axioms cut_second
end Cyclic.Orders.Nil.Model
