import OrdersGowersBalanceClosure
import OrdersDescentTorusAction
import OrdersNetworkPairSpace

/-! Character separation on the terminal layer. A diagonal translation
cancels between the factors of a paired readout. Translating just the
second point proves vanishing of its Haar integral. -/
noncomputable section
namespace Cyclic.Orders.Nil.Balance
open MeasureTheory Finset UnitAddTorus
open Sharp (Ext Z)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {d p k : ℕ} {G : Model d} {χ : Z d} {F : G.Readout}


def Active (G : Model d) (χ : Z d) : Prop :=
  ∃ z, G.level G.step z ∧ mFourier χ (Ext.torus z) ≠ 1

def FixedTop (G : Model d) (F : G.Readout) : Prop :=
  ∀ z, G.level G.step z → ∀ x, F (G.leftAction z x) = F x

theorem inactive_mode (G : Model d) (F : G.Readout) {χ : Z d} (hl : ¬Active G χ) :
    FixedTop G (G.topAction.mode F χ) := by
  intro z hz x
  have he : mFourier χ (Ext.torus z) = 1 := by
    by_contra hn
    exact hl ⟨z,hz,hn⟩
  rw [G.top_mode_level F χ hz,he,one_mul]

lemma haar_zero_of_translate (F : G.Readout) {c : ℂ} (hc : c ≠ 1) (z : Vec d)
    (h : ∀ y, F (G.leftAction z y) = c*F y) :
    (∫ y, F y ∂G.haar) = 0 := by
  have hp := G.haar_invariant z
  have hm := integral_map (μ := G.haar) hp.measurable.aemeasurable F.continuous.aestronglyMeasurable
  rw [hp.map_eq] at hm
  simp only [h,integral_const_mul] at hm
  exact (mul_eq_zero.mp (show (c-1) * (∫ y, F y ∂G.haar) = 0 by
    rw [sub_mul,one_mul,← hm,sub_self])).resolve_left (sub_ne_zero.mpr hc)

lemma active_mean (F : G.Readout) (hχ : Active G χ) :
    (∫ y, G.topAction.mode F χ y ∂G.haar) = 0 := by
  obtain ⟨z,hz,he⟩ := hχ
  exact haar_zero_of_translate _ he z (G.top_mode_level F χ hz)

def paired (G : Model d) (F : G.Readout) : C(Vec d × (Pair.H G).Space,ℂ) where
  toFun v := conj (F (Pair.fst G v.2)) * F (G.leftAction v.1 (Pair.snd G v.2))
  continuous_toFun :=
    (Complex.continuous_conj.comp (F.continuous.comp
      ((Pair.fst_continuous G).comp continuous_snd))).mul
    (F.continuous.comp (G.continuous_action.comp (continuous_fst.prodMk
      ((Pair.snd_continuous G).comp continuous_snd))))

lemma paired_apply (F : G.Readout) (a : Vec d) (v : (Pair.H G).Space) :
    (paired G F).curry a v = conj (F (Pair.fst G v)) * F (G.leftAction a (Pair.snd G v)) := rfl

lemma top_commute {x : Vec d} (hx : G.level G.step x) (a : Vec d) (y : G.Space) :
    G.leftAction a (G.leftAction x y) = G.leftAction x (G.leftAction a y) := by
  rw [← G.top_action_level hx,← G.top_action_level hx,G.topAction.commute]

lemma paired_fixed (F : G.Readout) (χ : Z d) (a : Vec d) :
    FixedTop (Pair.H G) ((paired G (G.topAction.mode F χ)).curry a) := by
  intro z hz x
  obtain ⟨y,hy,rfl⟩ := (Pair.top_iff G _).mp hz
  simp only [paired_apply,Pair.fst_action,Pair.snd_action,Pair.diag_left,Pair.diag_right,
    top_commute hy,G.top_mode_level F χ hy,map_mul]
  have he : conj (mFourier χ (Ext.torus y)) * mFourier χ (Ext.torus y) = 1 := by
    rw [Complex.conj_mul',Sharp.Vertical.mFourier_unit,Complex.ofReal_one,one_pow]
  rw [mul_mul_mul_comm,he,one_mul]

lemma paired_zero (hs : 2 ≤ G.step) (F : G.Readout) (hχ : Active G χ) (a : Vec d) :
    (∫ x, (paired G (G.topAction.mode F χ)).curry a x ∂(Pair.H G).haar) = 0 := by
  obtain ⟨z,hz,he⟩ := hχ
  have hz' : G.Agree 2 0 z := fun i hi => (hz i (hi.trans_le hs)).symm
  refine haar_zero_of_translate _ he (Pair.pack G 0 z) fun x => ?_
  rw [paired_apply,Pair.fst_action,Pair.snd_action,Pair.pack_left,Pair.pack_right G hz',
    top_commute hz,G.top_mode_level F χ hz,paired_apply]
  have h0 (y : G.Space) : G.leftAction 0 y = y := one_smul G.Point _
  rw [h0,mul_left_comm]

#print axioms paired_fixed
#print axioms paired_zero

end Cyclic.Orders.Nil.Balance
end
