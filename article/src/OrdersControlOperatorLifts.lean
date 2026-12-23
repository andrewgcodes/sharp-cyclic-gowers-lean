import OrdersNetworkPairSpace
import OrdersPartnersConditionalDefs
import OrdersCoordLayer

/-!
# Lifts for the two coordinates of the paired space

For the adjoint we condition directly on the *translated* second
coordinate. Its lifting action is the usual diagonal action conjugated
in the source group. This keeps the correlation identity exact.
-/
noncomputable section
namespace Cyclic.Orders.Nil.Pair
open MeasureTheory
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

def translated (a : Vec d) (z : (H G).Space) := G.leftAction a (snd G z)

def transport (a x : Vec d) := G.mul (G.mul (G.inv a) x) a

lemma action_zero (y : G.Space) : G.leftAction 0 y = y := one_smul G.Point y

lemma transport_continuous (a : Vec d) : Continuous (transport G a) :=
  G.continuous_mul.comp
    ((G.continuous_mul.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const)

lemma transport_zero (a : Vec d) : transport G a 0 = 0 := by simp [transport]

lemma transport_action (a x : Vec d) (y : G.Space) :
    G.leftAction a (G.leftAction (transport G a x) y) =
      G.leftAction x (G.leftAction a y) := by
  obtain ⟨z,rfl⟩ := G.project_surjective y
  simp only [Model.leftAction_project,transport,G.assoc,G.mul_inv_cancel]

lemma translated_action (a x : Vec d) (z : (H G).Space) :
    translated G a ((H G).leftAction ((diag G).toFun (transport G a x)) z) =
      G.leftAction x (translated G a z) := by
  rw [translated,snd_action,diag_right,transport_action,translated]

lemma transport_log {J : Submodule ℚ (VecQ d)} (hJ : G.ideal J) (a : Vec d) {x : Vec d}
    (hx : G.log x ∈ realSpace J) : G.log (transport G a x) ∈ realSpace J := by
  simpa only [G.inv_inv,transport] using hJ.conj_log (G.inv a) hx

lemma diag_action_continuous (p : Vec d → Vec d) (hp : Continuous p) :
    Continuous (Function.uncurry (fun x => (H G).leftAction ((diag G).toFun (p x)))) :=
  (H G).continuous_action.comp
    (((diag_continuous G).comp (hp.comp continuous_fst)).prodMk continuous_snd)

theorem lifts_fst : Lifts G (H G).haar (fst G) := by
  refine ⟨fst_continuous G,fst_preserving G,fun x => (H G).leftAction ((diag G).toFun x),
    diag_action_continuous G id continuous_id,?_,fun x => (H G).haar_invariant _,?_⟩
  · intro z
    simp only [Model.Hom.zero,action_zero]
  intro x z
  rw [fst_action,diag_left]

theorem lifts_translated (a : Vec d) : Lifts G (H G).haar (translated G a) := by
  refine ⟨(G.continuous_leftAction a).comp (snd_continuous G),
    (G.haar_invariant a).comp (snd_preserving G),
    fun x => (H G).leftAction ((diag G).toFun (transport G a x)),
    diag_action_continuous G _ (transport_continuous G a),?_,
    fun x => (H G).haar_invariant _,translated_action G a⟩
  intro z
  simp only [transport_zero,Model.Hom.zero,action_zero]

#print axioms transport_log
#print axioms lifts_fst
#print axioms lifts_translated
end Cyclic.Orders.Nil.Pair
