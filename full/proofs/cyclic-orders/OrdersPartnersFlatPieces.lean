import OrdersPartnersFlatDefs
import OrdersShortWindowLift

noncomputable section
namespace Cyclic.Orders.Nil.Flat
open Finset MeasureTheory Filter Topology
open Sharp (Torus haar rationalMass)
open scoped Classical BigOperators ComplexConjugate ENNReal
set_option autoImplicit false

variable {d r s M : ℕ} {G : Model d} {N : Submodule ℚ (VecQ d)}
variable (A : Frame G N r) (F : G.Readout) (p : Vec d × Vec d) (q : Vertex s → G.Space)

open Toral (mixed finiteHaar)
open scoped Toral.FiniteFactor
variable [NeZero M]

def move (G : Model d) (p : Vec d × Vec d) (h : Fin s → ZMod M) (x : ZMod M)
    (q : Vertex s → G.Space) (w : Vertex s) : G.Space :=
  G.leftAction (p.1 + ((affine x h w).val:ℝ) • p.2) (q w)

def piece (h : Fin s → ZMod M) (x : ZMod M) :=
  if wGood h x then A.flatTest s F (move G p h x q) else 0

omit [NeZero M] in
lemma piece_continuous (h : Fin s → ZMod M) (x : ZMod M) :
    Continuous (fun z : (Vec d × Vec d) × (Vertex s → G.Space) => piece A F z.1 z.2 h x) := by
  by_cases hg : wGood h x
  · simp only [piece,hg,if_true]
    apply (A.flatTest_continuous s F).comp
    refine continuous_pi fun w => ?_
    have hv : Continuous (fun z : (Vec d × Vec d) × (Vertex s → G.Space) =>
        z.1.1 + ((affine x h w).val:ℝ) • z.1.2) :=
      continuous_fst.fst.add ((continuous_const (y := ((affine x h w).val:ℝ))).smul continuous_fst.snd)
    have hx : Continuous (fun z : (Vec d × Vec d) × (Vertex s → G.Space) => z.2 w) :=
      (continuous_apply w).comp continuous_snd
    exact G.continuous_action.comp (hv.prodMk hx)
  simp only [piece,hg,if_false]
  exact continuous_const

omit [NeZero M] in
lemma piece_continuous_q (h : Fin s → ZMod M) (x : ZMod M) :
    Continuous (fun q => piece A F p q h x) :=
  (piece_continuous A F h x).comp (f := fun q : Vertex s → G.Space => (p,q))
    (continuous_const.prodMk continuous_id)

lemma integral_piece (h : Fin s → ZMod M) (x : ZMod M) :
    (∫ q, piece A F p q h x ∂G.haarCubes s) =
      (if wGood h x then (1:ℂ) else 0) * G.meanCube s F := by
  by_cases hg : wGood h x
  · simp only [piece,hg,if_true,one_mul]
    have hm := G.haarCubes_invariant s (wGood_cube G hg p)
    have he := integral_map (μ := G.haarCubes s) hm.measurable.aemeasurable
      (A.flatTest_continuous s F).aestronglyMeasurable
    rw [hm.map_eq] at he
    exact he.symm.trans (A.meanCube_flat_outer s F).symm
  simp [piece,hg]

omit [NeZero M] in
lemma product_piece (h : Fin s → ZMod M) (x : ZMod M) :
    (∫ b, ∫ z, ∏ w : Vertex s, Gowers.twist w.card
        (test A F p q w (affine z b w,affine x h w))
      ∂haar r ∂Toral.law (haar r) s) = piece A F p q h x := by
  by_cases hg : wGood h x
  · rw [piece,if_pos hg]
    simp only [test,if_pos (hg _)]
    rfl
  rw [piece,if_neg hg]
  have hn : ∃ w : Vertex s, ¬4*(affine x h w).val < M := not_forall.mp hg
  obtain ⟨w,hw⟩ := hn
  have hz (b : Fin s → Torus r) (z : Torus r) :
      (∏ v : Vertex s, Gowers.twist v.card
        (test A F p q v (affine z b v,affine x h v))) = 0 :=
    prod_eq_zero (mem_univ w) (by simp [test,hw])
  simp only [hz,MeasureTheory.integral_zero]

theorem mixed_pieces (hf : ∀ y, ‖F y‖ ≤ 1) :
    mixed ((haar r).prod (finiteHaar (ZMod M))) s (test A F p q) =
      𝔼 h : Fin s → ZMod M, 𝔼 x, piece A F p q h x := by
  rw [Toral.mixed_product s _ (test_measurable A F p q) (test_bound A F p q hf)]
  exact expect_congr rfl fun h _ => expect_congr rfl fun x _ => product_piece A F p q h x

#print axioms integral_piece
#print axioms mixed_pieces

end Cyclic.Orders.Nil.Flat
end
