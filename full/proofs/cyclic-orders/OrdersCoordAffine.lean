import OrdersCoordAffineAverage

/-! Two distinct integral times of the random affine polynomial in
ordered coordinates are independent Haar points. The starting points
are arbitrary and may differ. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open MeasureTheory
open scoped Classical
set_option autoImplicit false
variable {d n m : ℕ} (G : Model d)

theorem affine_pair_preserving (hne : n ≠ m) (x y : G.Space) :
    MeasurePreserving (fun p : Vec d × Vec d =>
      (G.leftAction (p.1 + (n:ℝ) • p.2) x, G.leftAction (p.1 + (m:ℝ) • p.2) y))
      ((cellMeasure d).prod (cellMeasure d)) (G.haar.prod G.haar) := by
  let R : Sample.Domain d → Vec d × Vec d := Prod.map Sharp.Ext.rep Sharp.Ext.rep
  have hR : MeasurePreserving R (Sample.uniform d) ((cellMeasure d).prod (cellMeasure d)) :=
    (Sharp.Ext.measurePreserving_rep d).prod (Sharp.Ext.measurePreserving_rep d)
  let f := fun p : Vec d × Vec d =>
    (G.leftAction (p.1 + (n:ℝ) • p.2) x, G.leftAction (p.1 + (m:ℝ) • p.2) y)
  have h (l : ℕ) (z : G.Space) :
      Continuous (fun p : Vec d × Vec d => G.leftAction (p.1 + (l:ℝ) • p.2) z) :=
    G.continuous_action.comp (f := fun p : Vec d × Vec d => (p.1 + (l:ℝ) • p.2,z))
      (by fun_prop)
  have hm : Measurable f := ((h n x).prodMk (h m y)).measurable
  refine ⟨hm,?_⟩
  change Measure.map f _ = _
  rw [← hR.map_eq,Measure.map_map hm hR.measurable]
  exact Sample.law_eq G hne x y

theorem affine_single_preserving (n : ℕ) (x : G.Space) :
    MeasurePreserving (fun p : Vec d × Vec d => G.leftAction (p.1 + (n:ℝ) • p.2) x)
      ((cellMeasure d).prod (cellMeasure d)) G.haar :=
  measurePreserving_fst.comp (G.affine_pair_preserving (Nat.ne_of_lt (Nat.lt_succ_self n)) x x)

theorem affine_pair (hne : n ≠ m) (x y : G.Space) (F : G.Space → G.Space → ℂ)
    (hF : Continuous (Function.uncurry F)) :
    (∫ p : Vec d × Vec d,
      F (G.leftAction (p.1 + (n:ℝ) • p.2) x) (G.leftAction (p.1 + (m:ℝ) • p.2) y)
        ∂(cellMeasure d).prod (cellMeasure d)) =
        ∫ z, ∫ w, F z w ∂G.haar ∂G.haar :=
  (Sample.integral_preserving (G.affine_pair_preserving hne x y) hF.stronglyMeasurable).trans
    (integral_prod _ (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)))

theorem affine_single (n : ℕ) (x : G.Space) (F : G.Space → ℂ) (hF : Continuous F) :
    (∫ p : Vec d × Vec d, F (G.leftAction (p.1 + (n:ℝ) • p.2) x)
      ∂(cellMeasure d).prod (cellMeasure d)) = ∫ z, F z ∂G.haar :=
  Sample.integral_preserving (G.affine_single_preserving n x) hF.stronglyMeasurable

#print axioms affine_pair_preserving
#print axioms affine_single_preserving
#print axioms affine_pair
#print axioms affine_single
end Cyclic.Orders.Nil.Model
