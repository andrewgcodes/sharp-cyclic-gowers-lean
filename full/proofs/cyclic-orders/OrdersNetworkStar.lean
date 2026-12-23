import OrdersNetworkIndependent

/-! Independence of the base and any selection of singleton vertices,
and independence of every pair of distinct vertices. -/

noncomputable section
namespace Cyclic.Orders.Nil.Model
open MeasureTheory Sampling
open scoped Classical
set_option autoImplicit false
variable {d : ℕ} (G : Model d)
open Finset
variable {a b : ℕ}

def starVertex (e : Fin b ↪ Fin a) : Fin (b+1) → Vertex a :=
  Fin.cases ∅ (fun j => {e j})

lemma linear_cube (x : Vec d) (c : ℤ) (h : Fin a → ℤ) :
    G.Cube (fun v => ((affine c h v : ℤ) : ℝ) • x) := by
  apply (G.cube_iff _).mpr
  intro i
  have hp := ((Coord.BoolPoly.affine_poly c h).scale (x i)).weak (G.positive i)
  simpa only [Pi.smul_apply,smul_eq_mul,mul_comm (x i)] using hp

lemma separates_star (e : Fin b ↪ Fin a) : G.Separates (starVertex e) := by
  intro i x
  cases i using Fin.cases with
  | zero =>
    refine ⟨_,G.linear_cube x 1 (fun _ : Fin a => -1),?_,?_⟩
    · simp [starVertex,affine]
    intro j hj
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
    simp [starVertex,affine]
  | succ k =>
    refine ⟨_,G.linear_cube x 0 (Pi.single (e k) 1),?_,?_⟩
    · simp [starVertex,affine]
    intro j hj
    cases j using Fin.cases with
    | zero => simp [starVertex,affine]
    | succ j =>
      have h : k ≠ j := fun he => hj (congrArg Fin.succ he.symm)
      simp [starVertex,affine,h]

theorem star_marginal (e : Fin b ↪ Fin a) :
    MeasurePreserving (fun (q : Vertex a → G.Space) i => q (starVertex e i))
      (G.haarCubes a) (Measure.pi (fun _ : Fin (b+1) => G.haar)) :=
  G.independent (G.separates_star e)

lemma move_pair {u v : Vertex a} (huv : u ≠ v) (x : Vec d) :
    ∃ c : Vertex a → Vec d, G.Cube c ∧ c u = x ∧ c v = 0 := by
  have h : ∃ j, ¬(j ∈ u ↔ j ∈ v) := by
    by_contra! he
    exact huv (Finset.ext he)
  obtain ⟨j,hj⟩ := h
  by_cases hj' : j ∈ u
  · have hv : j ∉ v := fun h => hj (iff_of_true hj' h)
    refine ⟨_,G.linear_cube x 0 (Pi.single j 1),?_,?_⟩ <;>
      simp [affine,Pi.single_apply,hj',hv]
  have hv : j ∈ v := by_contra fun h => hj (iff_of_false hj' h)
  refine ⟨_,G.linear_cube x 1 (Pi.single j (-1)),?_,?_⟩ <;>
    simp [affine,Pi.single_apply,hj',hv]

theorem pair_marginal (u v : Vertex a) (huv : u ≠ v) :
    MeasurePreserving (fun q : Vertex a → G.Space => (q u,q v)) (G.haarCubes a)
      (G.haar.prod G.haar) := by
  have hm : Measurable (fun q : Vertex a → G.Space => (q u,q v)) :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  refine ⟨hm,(Measure.prod_eq ?_).symm⟩
  intro S T hS hT
  have h := G.marginal_restrict u (measurable_pi_apply v hT) (by
    intro x
    obtain ⟨c,hc,he,hv⟩ := G.move_pair huv x
    refine ⟨c,hc,he,?_⟩
    ext q
    simp only [Set.mem_preimage,hv,leftAction_zero])
  have he := congrArg (fun μ : Measure G.Space => μ S) h
  rw [Measure.map_apply (measurable_pi_apply u) hS,Measure.restrict_apply (measurable_pi_apply u hS),
    Measure.smul_apply,smul_eq_mul,(G.marginal a v).measure_preimage hT.nullMeasurableSet] at he
  rw [Measure.map_apply hm (hS.prod hT),mul_comm]
  exact he

#print axioms star_marginal
#print axioms pair_marginal
end Cyclic.Orders.Nil.Model
end
