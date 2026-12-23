import SharpGowersPairReadout
import SharpCoordHaarGroup

/-! A shift on the upper face alone makes the paired readout a
nontrivial eigenfunction of a Haar-preserving transformation. -/
noncomputable section
namespace Cyclic.Sharp.Balance.Pair
open Coord Vertical
open MeasureTheory (Measure)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {d p : ℕ} (G : Model d)

variable (k : ℕ)

open UnitAddTorus MeasureTheory
variable {G k}
variable {l : Z (count G k)} {f : Regular.Readout G}
variable (hk : k=2 ∨ k=3) (hd : degree G k) (hf : Pure G k l f)

include hk hd hf
lemma eigen (a : Vec d) (b : Vec (count G k)) (v : (model G k).Space) :
    (output hk hd hf).curry a
      ((model G k).leftAction (encode G k 0 (lift G k b)) v) =
      mFourier l (Ext.torus b) * (output hk hd hf).curry a v := by
  have hs : Sync G 0 (lift G k b) := by
    rw [Sync,map_zero,part_other G 1 b (by omega)]
  obtain ⟨w,rfl⟩ := (model G k).project_surjective v
  have hw := sync G k w
  rw [← encode_base_tip G k w,Model.leftAction_project,← encode_mul G k hs hw,
    output_encode hk hd hf _ (sync_mul G hs hw),output_encode hk hd hf _ hw,
    G.zero_mul,product_shift hd hf]

lemma zero_mean (hl : l ≠ 0) (a : Vec d) :
    (∫ y, (output hk hd hf).curry a y ∂(model G k).haar) = 0 := by
  obtain ⟨N,hN⟩ := detect hl
  obtain ⟨x,hx⟩ := hN (N+1) (by omega)
  let b := Ext.rep (embed (N+1) (count G k) x)
  have he : mFourier l (Ext.torus b) ≠ 1 := by
    unfold b
    rw [Ext.torus_rep]
    exact hx
  have hm := (model G k).haar_invariant (encode G k 0 (lift G k b))
  have h := integral_map (μ := (model G k).haar) hm.measurable.aemeasurable
    ((output hk hd hf).curry a).continuous.aestronglyMeasurable
  rw [hm.map_eq] at h
  simp only [eigen hk hd hf,integral_const_mul] at h
  exact (mul_eq_zero.mp (show (mFourier l (Ext.torus b)-1) *
    (∫ y, (output hk hd hf).curry a y ∂(model G k).haar) = 0 by
    rw [sub_mul,one_mul,← h,sub_self])).resolve_left (sub_ne_zero.mpr he)

#print axioms eigen
#print axioms zero_mean

end Cyclic.Sharp.Balance.Pair
end
