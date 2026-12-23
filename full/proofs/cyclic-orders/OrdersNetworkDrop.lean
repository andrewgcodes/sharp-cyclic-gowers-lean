import OrdersNetworkDropTrace
import OrdersNetworkDropSlope
import ControlRadial

/-! A rational quotient with small expected rank defect on additive
triples. The subspace is chosen before extending the scalars. The only
randomness used in the trace estimate is pairwise independence. -/

noncomputable section
namespace Cyclic.Orders.Drop
open Finset Module
open scoped Classical BigOperators
set_option autoImplicit false
variable {m d : ℕ} {ι : Type} [Fintype ι] [Nonempty ι] {α : ℝ}
open Sharp.Vertical (realSpace realSpace_finrank realQ)
open Sharp (VecQ)
open Coord (Vec)
open Gowers.Rank
variable {H : Type} [AddCommGroup H] [Fintype H]
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

lemma real_triples {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U : H → Submodule ℝ E) (hd : ∀ x, finrank ℝ (U x) ≤ d)
    (ha : 0 < α) (h : Slope U (3/2*α)) :
    (𝔼 z : H × H, (defect (U z.1) (U z.2) (U (z.1+z.2)):ℝ)) ≤ 12*α*d := by
  obtain ⟨T,hT⟩ := Control.radial U (α := 3/2*α) (β := 2*α) (by positivity) (by linarith)
    (fun W => (expect_le_expect (fun i _ => by rw [inf_comm (U i) W])).trans (h W))
  let A := fun x => (U x).map T.toLinearMap
  have hm (i : H) : (𝔼 j, overlap (A i) (A j)) ≤ 2*α*d := by
    apply le_trans (overlap_mean A (A i) hT)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [show A i = _ from rfl,LinearEquiv.finrank_map_eq]
    exact Nat.cast_le.mpr (hd i)
  have hp (z : H × H) :
      (defect (U z.1) (U z.2) (U (z.1+z.2)):ℝ) ≤ 2 * loss A z := by
    rw [← defect_map T]
    exact defect_le _ _ _
  refine (expect_le_expect (s := univ) (fun z _ => hp z)).trans ?_
  rw [← mul_expect]
  exact (mul_le_mul_of_nonneg_left (mean_loss A hm) (by norm_num :
    (0:ℝ) ≤ 2)).trans_eq (by ring)

lemma rat_triples (U : H → Submodule ℚ (VecQ m)) (hd : ∀ x, finrank ℚ (U x) ≤ d)
    (ha : 0 < α) (h : Slope U α) :
    (𝔼 z : H × H, (defect (U z.1) (U z.2) (U (z.1+z.2)):ℝ)) ≤ 12*α*d := by
  have he (i) : finrank ℝ (realImage (U i)) ≤ d := (realImage_dim _).trans_le (hd i)
  have hh := real_triples (fun i => realImage (U i)) he ha
    ((h.real ha.le).transport (toL2 m))
  simpa only [realImage_defect] using hh

theorem Slope.triples {U : H → Submodule ℚ V} (h : Slope U α)
    (hd : ∀ x, finrank ℚ (U x) ≤ d) (ha : 0 < α) :
    (𝔼 z : H × H, (defect (U z.1) (U z.2) (U (z.1+z.2)):ℝ)) ≤ 12*α*d := by
  let e := (finBasis ℚ V).equivFun
  have he (i) : finrank ℚ ((U i).map e.toLinearMap) ≤ d := (e.finrank_map_eq _).trans_le (hd i)
  have hh := rat_triples (fun i => (U i).map e.toLinearMap) he ha (h.transport e)
  simpa only [defect_map] using hh

theorem triple (U : H → Submodule ℚ V) (d : ℕ) (hd : ∀ x, finrank ℚ (U x) ≤ d)
    {α : ℝ} (hα : 0 < α) :
    ∃ W : Submodule ℚ V, (finrank ℚ W:ℝ) ≤ d / α ∧
      (𝔼 z : H × H, (defect ((U z.1).map W.mkQ) ((U z.2).map W.mkQ)
        ((U (z.1+z.2)).map W.mkQ):ℝ)) ≤ 12*α*d := by
  obtain ⟨W,hW,h⟩ := choose U d hd hα
  exact ⟨W,hW,h.triples (fun x => (Submodule.finrank_map_le W.mkQ (U x)).trans (hd x)) hα⟩

#print axioms Slope.triples
#print axioms triple
end Cyclic.Orders.Drop
end
