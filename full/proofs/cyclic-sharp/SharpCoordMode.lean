import SharpCoordModeShift
import SharpDenomVerticalPoly
import SharpDescentPoly

/-! The automorphy phase has total Boolean degree at most two on every
affine configuration of real lifts and integer labels. Every individual
mode can also be tested nontrivially on a fixed vertical torus. -/
noncomputable section
namespace Cyclic.Sharp.Vertical
open MeasureTheory UnitAddTorus Coord Finset
open scoped ComplexConjugate Matrix
set_option autoImplicit false
variable {d q : ℕ} (G : Model d)

lemma lin_poly {f : Vec d → ℝ} (hf : Resolution.Lin f) {a : Vertex q → Vec d}
    (ha : ∀ i, BoolPoly 1 (fun u => a u i)) : BoolPoly 1 (fun u => f (a u)) := by
  obtain ⟨b,hb⟩ := hf
  simp only [hb,Resolution.dot]
  exact (BoolPoly.grading q).sum (f := fun i u => b i * a u i) (fun i _ => (ha i).scale _)

lemma quad_poly {f : Vec d → ℝ} (hf : Resolution.Quad f) {a : Vertex q → Vec d}
    (ha : ∀ i, BoolPoly 1 (fun u => a u i)) : BoolPoly 2 (fun u => f (a u)) := by
  obtain ⟨A,B,c,h⟩ := hf
  have hl (b : Vec d) : BoolPoly 1 (fun u => Resolution.dot b (a u)) :=
    lin_poly (f := Resolution.dot b) ⟨b,fun _ => rfl⟩ ha
  have hx : BoolPoly 2 (fun u => Resolution.dot (Resolution.lin A (a u)) (a u)) :=
    (BoolPoly.grading q).sum
      (f := fun i u => Resolution.dot (Resolution.row A i) (a u) * a u i)
      (fun i _ => (hl _).mul (ha i))
  have hh := (hx.sub ((hl (Resolution.diag A)).weak (by decide : 1 ≤ 2))).scale (2:ℝ)⁻¹
  simp only [← h,Resolution.ev,Resolution.quad,div_eq_inv_mul]
  exact ((BoolPoly.const c).add ((hl B).weak (by decide : 1 ≤ 2))).add hh

variable (χ : Z (count G 3)) (n : Z (count G 1))

theorem modePhase_degree_of {a : Vertex q → Horiz G} {l : Vertex q → Z (count G 2)}
    (ha : ∀ i, BoolPoly 1 (fun u => a u i))
    (hl : ∀ i, BoolPoly 1 (fun u => (l u i:ℝ))) :
    BoolPoly 2 (fun u => modePhase G χ n (a u,l u)) := by
  have hp (i : Fin (count G 2)) :
      BoolPoly 1 (fun u => (((l u + M G χ *ᵥ n) i : ℤ) : ℝ)) := by
    simp only [Pi.add_apply,Int.cast_add]
    exact (hl i).add (BoolPoly.const _)
  apply BoolPoly.add (f := fun u => pairing (l u + M G χ *ᵥ n) (w₂ G (a u) (realZ n)))
    (g := fun u => pairing χ (w₃ G (a u) (realZ n)))
  · exact (BoolPoly.grading q).sum (s := univ)
      (f := fun i u => (((l u + M G χ *ᵥ n) i : ℤ) : ℝ) * w₂ G (a u) (realZ n) i)
      (fun i _ => (hp i).mul (lin_poly (w₂_lin G (realZ n) i) ha))
  · exact (BoolPoly.grading q).sum (s := univ)
      (f := fun i u => (χ i:ℝ) * w₃ G (a u) (realZ n) i)
      (fun i _ => (quad_poly (w₃_quad G (realZ n) i) ha).scale _)

theorem modePhase_degree (x : Horiz G × Z (count G 2))
    (h : Fin q → Horiz G × Z (count G 2)) :
    BoolPoly 2 (fun v => modePhase G χ n (Coord.affine x h v)) := by
  refine modePhase_degree_of G χ n (a := fun u => (Coord.affine x h u).1)
    (l := fun u => (Coord.affine x h u).2) ?_ ?_
  · intro i
    simpa only [Coord.affine,Gowers.vertex,Prod.fst_add,Prod.fst_sum,Pi.add_apply,Finset.sum_apply]
      using! Lower.real_vertex (fun j => (h j).1 i) (x.1 i)
  · intro i
    simpa only [Coord.affine,Prod.snd_add,Prod.snd_sum,Pi.add_apply,Finset.sum_apply]
      using BoolPoly.affine_poly (x.2 i) (fun j => (h j).2 i)

theorem modePhase_difference (x : Horiz G × Z (count G 2))
    (h : Fin q → Horiz G × Z (count G 2)) (hq : 3 ≤ q) :
    ∑ u : Vertex q, (-1:ℝ)^(q+u.card) * modePhase G χ n (Coord.affine x h u) = 0 :=
  (modePhase_degree G χ n x h).alternating hq

lemma torus_eq_of_diff {k : ℕ} (x y : Torus k) (h : integral (Ext.rep y - Ext.rep x)) :
    x = y := by
  choose z hz using h
  have he : Ext.rep y = Ext.rep x + (fun i => (z i:ℝ)) := by
    funext i
    rw [Pi.add_apply,← hz,Pi.sub_apply]
    ring
  have hh := congrArg Ext.torus he
  rw [Ext.torus_rep,Ext.torus_add,Ext.torus_int,Ext.torus_rep,add_zero] at hh
  exact hh.symm

theorem Q_injective (a : Horiz G) :
    Function.Injective (fun u : Torus (count G 2) × Torus (count G 3) => Q G a u.1 u.2) := by
  rintro ⟨x,z⟩ ⟨y,w⟩ he
  have hv : G.EquivMod (point G a (Ext.rep x) (Ext.rep z))
      (point G a (Ext.rep y) (Ext.rep w)) := G.project_eq.mp he
  have hh : integral (V G (Ext.rep y - Ext.rep x) (Ext.rep w - Ext.rep z)) := by
    have e := point_right G a (Ext.rep x) (Ext.rep y - Ext.rep x) (Ext.rep z)
      (Ext.rep w - Ext.rep z)
    rw [add_sub_cancel,add_sub_cancel] at e
    rw [Model.EquivMod,← e,G.inv_mul_cancel] at hv
    exact hv
  have hi := (point_integral G 0 (Ext.rep y - Ext.rep x) (Ext.rep w - Ext.rep z)).mp
    (by simpa [point,s] using hh)
  exact Prod.ext (torus_eq_of_diff x y hi.2.1) (torus_eq_of_diff z w hi.2.2)

theorem mode_witness (a : Horiz G) (l : Z (count G 2)) (χ : Z (count G 3)) :
    ∃ f : G.Space → ℂ, mode G f a l χ = 1 := by
  let q := fun u : Torus (count G 2) × Torus (count G 3) => Q G a u.1 u.2
  let h := fun u : Torus (count G 2) × Torus (count G 3) => mFourier l u.1 * mFourier χ u.2
  let f := Function.extend q h (fun _ => 0)
  have he (x z) : f (Q G a x z) = mFourier l x * mFourier χ z :=
    (Q_injective G a).extend_apply h _ (x,z)
  have hc {k : ℕ} (v : Z k) (x : Torus k) :
      mFourier v x * conj (mFourier v x) = 1 := by
    rw [mul_comm]; exact Twist.unit_cancel (mFourier_unit _ _)
  have hh (x) : topMode G f a χ x = mFourier l x := by
    rw [topMode_eq]
    simp only [he,mul_assoc,hc,mul_one]
    simp
  refine ⟨f,?_⟩
  rw [mode_eq]
  simp only [hh,hc]
  simp

theorem mode_nonzero (a : Horiz G) (l : Z (count G 2)) (χ : Z (count G 3)) :
    ∃ f : G.Space → ℂ, mode G f a l χ ≠ 0 := by
  obtain ⟨f,hf⟩ := mode_witness G a l χ
  exact ⟨f,hf.trans_ne one_ne_zero⟩

#print axioms modePhase_degree
#print axioms modePhase_difference
#print axioms Q_injective
#print axioms mode_nonzero
end Cyclic.Sharp.Vertical
