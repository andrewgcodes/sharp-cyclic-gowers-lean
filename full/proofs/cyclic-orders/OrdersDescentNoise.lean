import OrdersDescentModeDefs
import SharpDescentBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Independent edge shifts plus an independent displacement of the base
fill the whole vertex torus. In the alternating product of a character
only the extra base displacement remains. -/

noncomputable section
namespace Cyclic.Orders.Nil.Noise
open MeasureTheory UnitAddTorus Finset
open Cyclic.Sharp (Torus Z haar torus_char_add torus_char_zero)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {a t : ℕ}

def spread (a t : ℕ) : (Torus t × EdgeNoise a t) →+ (Vertex a → Torus t) :=
  AddMonoidHom.mk' (fun p w => (if w = ∅ then p.1 else 0) + mask p.2 w) (by
    intro x y
    funext w
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mask, sum_add_distrib]
    split <;> abel)

lemma spread_apply (p : Torus t × EdgeNoise a t) (w : Vertex a) :
    spread a t p w = (if w = ∅ then p.1 else 0) + mask p.2 w := rfl

lemma cont (a t : ℕ) : Continuous (spread a t) := by
  apply continuous_pi
  intro w
  simp only [spread_apply]
  by_cases hw : w = ∅
  · simp only [if_pos hw]
    exact continuous_fst.add ((mask_continuous _).comp continuous_snd)
  simp only [if_neg hw, zero_add]
  exact (mask_continuous _).comp continuous_snd

lemma one_edge (i : Fin a) (w : Vertex a) (hi : i ∉ w) (z : Torus t) :
    spread a t (0, Pi.single i (Pi.single w z)) =
      Pi.single (insert i w) z + Pi.single w z := by
  funext v
  have hh : mask (Pi.single i (Pi.single w z)) v = (Pi.single w z : Vertex a → Torus t) (v.erase i) := by
    rw [mask, sum_eq_single_of_mem i (mem_univ _), Pi.single_eq_same]
    intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  rw [spread_apply, hh, Pi.add_apply]
  by_cases hv : i ∈ v
  · have hn : v ≠ w := by rintro rfl; exact hi hv
    have he : v.erase i = w ↔ v = insert i w := by
      constructor
      · intro h; rw [← h, insert_erase hv]
      · intro h; rw [h, erase_insert hi]
    simp [Pi.single_apply,hn,he]
  · have hn : v ≠ insert i w := by rintro rfl; simp at hv
    simp [Pi.single_apply, hn, erase_eq_of_notMem hv]

lemma single_mem (v : Vertex a) (z : Torus t) : Pi.single v z ∈ (spread a t).range := by
  induction v using Finset.induction_on with
  | empty =>
    refine ⟨(z,0), ?_⟩
    funext w
    simp [spread_apply, mask, Pi.single_apply]
  | @insert i w hi ih =>
    have hx : Pi.single (insert i w) z + Pi.single w z ∈ (spread a t).range :=
      ⟨_, one_edge i w hi z⟩
    simpa only [add_sub_cancel_right] using (spread a t).range.sub_mem hx ih

theorem onto (a t : ℕ) : Function.Surjective (spread a t) := by
  intro g
  change g ∈ (spread a t).range
  rw [← univ_sum_single g]
  exact AddSubgroup.sum_mem _ fun w _ => single_mem w (g w)

theorem vertexBorel (a t : ℕ) : BorelSpace (Vertex a → Torus t) :=
  Pi.borelSpace (X := fun _ : Vertex a => Torus t)

attribute [local instance] vertexBorel

theorem edgeBorel (a t : ℕ) : BorelSpace (EdgeNoise a t) :=
  Pi.borelSpace (X := fun _ : Fin a => Vertex a → Torus t)

attribute [local instance] edgeBorel

theorem preserving (a t : ℕ) :
    MeasurePreserving (spread a t) ((haar t).prod (edgeHaar a t)) (vertexHaar a t) := by
  let : Measure.IsAddHaarMeasure (vertexHaar a t) := Measure.pi.isAddHaarMeasure _
  let : Measure.IsAddHaarMeasure (edgeHaar a t) := Measure.pi.isAddHaarMeasure _
  let μ := (haar t).prod (edgeHaar a t)
  let : Measure.IsAddHaarMeasure μ := Measure.prod.instIsAddHaarMeasure (haar t) (edgeHaar a t)
  let : Measure.IsAddHaarMeasure (μ.map (spread a t)) :=
    Measure.isAddHaarMeasure_map_of_isFiniteMeasure _ _ (cont a t) (onto a t)
  let : IsProbabilityMeasure (μ.map (spread a t)) :=
    Measure.isProbabilityMeasure_map (cont a t).measurable.aemeasurable
  exact ⟨(cont a t).measurable,
    Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure (μ.map (spread a t)) _⟩

def flip (i : Fin a) (v : Vertex a) := if i ∈ v then v.erase i else insert i v

lemma flip_ne (i : Fin a) (v : Vertex a) : flip i v ≠ v := by
  intro he
  have h : i ∈ flip i v ↔ i ∈ v := by rw [he]
  by_cases hi : i ∈ v <;> simp [flip,hi] at h

lemma flip_flip (i : Fin a) (v : Vertex a) : flip i (flip i v) = v := by
  by_cases hi : i ∈ v <;> simp [flip,hi]

lemma pair_cancel (χ : Z t) (i : Fin a) (g : Vertex a → Torus t)
    (v : Vertex a) (hi : i ∉ v) :
    Gowers.twist v.card (mFourier χ (g (v.erase i))) *
      Gowers.twist (insert i v).card (mFourier χ (g ((insert i v).erase i))) = 1 := by
  rw [card_insert_of_notMem hi, erase_insert hi, erase_eq_of_notMem hi,
    Gowers.twist_succ, Complex.mul_conj, Complex.normSq_eq_norm_sq, Gowers.norm_twist]
  have hn : ‖mFourier χ (g v)‖ = 1 := by
    rw [Sharp.Readout.character_dot, Circle.norm_coe]
  simp [hn]

lemma axis_cancel (χ : Z t) (i : Fin a) (g : Vertex a → Torus t) :
    ∏ v : Vertex a, Gowers.twist v.card (mFourier χ (g (v.erase i))) = 1 := by
  refine prod_involution (fun v _ => flip i v) ?_ (fun v _ _ => flip_ne i v)
    (fun _ _ => mem_univ _) (fun v _ => flip_flip i v)
  intro v _
  by_cases hi : i ∈ v
  · rw [mul_comm]
    simpa only [flip, if_pos hi, insert_erase hi] using pair_cancel χ i g (v.erase i)
      (notMem_erase i v)
  simpa only [flip, if_neg hi] using pair_cancel χ i g v hi

lemma balanced (χ : Z t) (z : EdgeNoise a t) :
    ∏ w : Vertex a, Gowers.twist w.card (mFourier χ (mask z w)) = 1 := by
  suffices ∀ S : Finset (Fin a), (∏ w : Vertex a, Gowers.twist w.card
      (mFourier χ (∑ i ∈ S, z i (w.erase i)))) = 1 from this univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp [torus_char_zero]
  | @insert i S hi ih =>
    simp only [sum_insert hi, torus_char_add, Gowers.twist_mul, prod_mul_distrib,
      ih, mul_one]
    exact axis_cancel χ i (z i)

theorem character (χ : Z t) (p : Torus t × EdgeNoise a t) :
    ∏ w : Vertex a, Gowers.twist w.card (mFourier χ (spread a t p w)) = mFourier χ p.1 := by
  simp only [spread_apply, torus_char_add, Gowers.twist_mul, prod_mul_distrib, balanced, mul_one]
  rw [prod_eq_single_of_mem ∅ (mem_univ _)]
  · simp [Gowers.twist]
  · intro w _ hw
    simp [hw,torus_char_zero]

#print axioms preserving
#print axioms character
end Cyclic.Orders.Nil.Noise
end
