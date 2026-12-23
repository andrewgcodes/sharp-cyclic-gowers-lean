import SharpDescentRounded
import SharpDescentCube

/-! Evaluating the binomial quadratic on the affine rounded time gives a
Boolean cubic. The phase product is therefore one on every qualifying
four-cube, including quotient cubes crossing a fundamental-cell cut. -/
noncomputable section
namespace Cyclic.Sharp.Obstruction
open Coord Sparse Finset
open Coord.Resolution (Mat ev quad dot lin diag)
open Vertical (realZ)
set_option autoImplicit false

variable {r n a b : ℕ}

lemma dot_poly {u v : Vertex n → Vec r} (hu : ∀ i, BoolPoly a (fun w => u w i))
    (hv : ∀ i, BoolPoly b (fun w => v w i)) :
    BoolPoly (a+b) (fun w => dot (u w) (v w)) :=
  (BoolPoly.grading n).sum (s := univ) (f := fun i w => u w i * v w i)
    (fun i _ => (hu i).mul (hv i))

lemma lin_poly {A : Vertex n → Mat r} {u : Vertex n → Vec r}
    (hA : ∀ i, BoolPoly 1 (fun w => A w i)) (hu : ∀ i, BoolPoly 1 (fun w => u w i))
    (j : Fin r) : BoolPoly 2 (fun w => lin (A w) (u w) j) :=
  dot_poly (u := fun w => Resolution.row (A w) j) (fun i => hA s(j,i)) hu

lemma quad_poly {A : Vertex n → Mat r} {u : Vertex n → Vec r}
    (hA : ∀ i, BoolPoly 1 (fun w => A w i)) (hu : ∀ i, BoolPoly 1 (fun w => u w i)) :
    BoolPoly 3 (fun w => quad (A w) (u w)) := by
  have hp := dot_poly (u := fun w => lin (A w) (u w)) (lin_poly hA hu) hu
  have hd := dot_poly (u := fun w => diag (A w)) (fun i => hA s(i,i)) hu
  simpa only [quad,div_eq_inv_mul] using
    (hp.sub (hd.weak (by decide : 1+1 ≤ 3))).scale ((2:ℝ)⁻¹)

lemma ev_poly {A : Vertex n → Mat r} {B u : Vertex n → Vec r} {c : Vertex n → ℝ}
    (hA : ∀ i, BoolPoly 1 (fun w => A w i)) (hB : ∀ i, BoolPoly 2 (fun w => B w i))
    (hc : BoolPoly 3 c) (hu : ∀ i, BoolPoly 1 (fun w => u w i)) :
    BoolPoly 3 (fun w => ev (A w) (B w) (c w) (u w)) :=
  (hc.add (dot_poly hB hu)).add (quad_poly hA hu)

lemma slot_poly {x : Vertex n → Vec (dim r)} (hx : (model r).Cube x) (s : Slot r) :
    BoolPoly (Shift.wt () s) (fun w => Shift.get (read r (x w)) s) := by
  have h := hx.boolPoly (Shift.key () s)
  rw [model,Shift.model_weight] at h
  simp only [read,Shift.read_get]
  exact h

def value (r : ℕ) (x : Vec (dim r)) :=
  ev (read r x).A ((read r x).B ()) ((read r x).p.v ()) (-realZ (rounded (time r x)))

theorem value_poly {x : Vertex n → Vec (dim r)} (hx : (model r).Cube x)
    (hc : ∀ w i, |centered (time r (x w)) i| < 1/4) :
    BoolPoly 3 (fun w => value r (x w)) := by
  have ha (i : Fin r) : BoolPoly 1 (fun w => time r (x w) i) := slot_poly hx (.time i)
  exact ev_poly (A := fun w => (read r (x w)).A) (B := fun w => (read r (x w)).B ())
    (c := fun w => (read r (x w)).p.v ())
    (u := fun w => -realZ (rounded (time r (x w))))
    (fun i => slot_poly hx (.quad i)) (fun i => slot_poly hx (.aff () i))
    (slot_poly hx (.v ())) (argument_poly ha hc)

theorem phase_cube {x : Vertex 4 → Vec (dim r)} (hx : (model r).Cube x)
    (hc : ∀ w i, |centered (time r (x w)) i| < 1/4) :
    ∏ w, Gowers.twist w.card (phase r (x w)) = 1 :=
  Lower.cubic_cancel (value_poly hx hc)

theorem phase_cube_mod {x : Vertex 4 → Vec (dim r)} (hx : (model r).CubeMod x)
    (hc : ∀ w i, |centered (time r (x w)) i| < 1/4) :
    ∏ w, Gowers.twist w.card (phase r (x w)) = 1 := by
  obtain ⟨c,hc',he⟩ := hx
  have hb (w : Vertex 4) (i : Fin r) : |centered (time r (c w)) i| < 1/4 := by
    rw [centered_equiv (he w)]
    exact hc w i
  simp only [← fun w => phase_equiv (he w)]
  exact phase_cube hc' hb

#print axioms ev_poly
#print axioms value_poly
#print axioms phase_cube_mod

end Cyclic.Sharp.Obstruction
