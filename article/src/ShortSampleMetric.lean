import ShortSampleOrbit

/-! Every vertex evaluation maps a generator to a generator or to
the identity. This gives contraction from the word metric, and the
dimension factor below for the coordinate chain metric. -/

noncomputable section
namespace Cyclic.Coord.Sampling
open Finset
set_option autoImplicit false

variable {d q : ℕ} (G : Model d) (t : Vertex q)

lemma eval_axis (i : Fin (dim G q)) (r : ℝ) :
    ‖(ev G q t).toFun (axis i r)‖ ≤ ‖axis i r‖ := by
  revert i
  refine all_keys G q ?_
  intro i s
  change ‖decode G q (axis (key G q i s) r) t‖ ≤ _
  rw [decode_axis, norm_axis]
  split
  · exact (norm_axis _ _).le
  · rw [norm_zero]
    exact abs_nonneg _

lemma eval_step {b : Vec (dim G q)} (hb : Model.isAxis b) (x : Vec (dim G q)) :
    G.dist ((ev G q t).toFun x) ((ev G q t).toFun ((cubeModel G q).mul b x)) ≤ ‖b‖ := by
  rw [Model.Hom.mul]
  obtain ⟨i,r,rfl⟩ := hb
  exact (G.dist_step _ _).trans (eval_axis G t i r)

lemma eval_chain {x y : Vec (dim G q)} {r : ℝ}
    (h : (cubeModel G q).Chain Model.isAxis x y r) :
    G.dist ((ev G q t).toFun x) ((ev G q t).toFun y) ≤ r := by
  induction h with
  | refl => exact (G.dist_self _).le
  | @step y _ _ b hb ih =>
    exact (G.dist_triangle _ _ _).trans (add_le_add ih (eval_step G t hb y))
  | @back y _ _ b hb ih =>
    refine (G.dist_triangle _ _ _).trans (add_le_add ih ?_)
    rw [G.dist_symm]
    simpa only [Model.mul_inv_cancel] using eval_step G t hb ((cubeModel G q).mul ((cubeModel G q).inv b) y)

theorem eval_dist (x y : Vec (dim G q)) :
    G.dist (decode G q x t) (decode G q y t) ≤ (dim G q : ℝ) * (cubeModel G q).dist x y := by
  apply le_trans _ ((cubeModel G q).compare_word x y).2
  apply le_csInf ((cubeModel G q).word_costs_nonempty x y)
  rintro r ⟨z,hz,he⟩
  have hh := eval_chain G t hz
  rw [G.dist_congr (.refl _) ((ev G q t).equiv he)] at hh
  exact hh

theorem orbit_dist {H K : Type} [AddCommGroup H] [AddCommGroup K]
    {g : K → Vec d} (hg : G.Polynomial g) (b : K) (L : H →+ K) (v : Fin q → K) :
    ∃ P : H → Vec (dim G q), (cubeModel G q).Polynomial P ∧
      ∀ x y t, G.dist (g (affine (b + L x) v t)) (g (affine (b + L y) v t)) ≤
        (dim G q : ℝ) * (cubeModel G q).dist (P x) (P y) := by
  obtain ⟨P,hp,he⟩ := sample_orbit hg b L v
  refine ⟨P,hp,fun x y s => ?_⟩
  rw [← G.dist_congr (he x s) (he y s)]
  exact eval_dist G s _ _

#print axioms eval_dist
#print axioms orbit_dist
end Cyclic.Coord.Sampling
end
