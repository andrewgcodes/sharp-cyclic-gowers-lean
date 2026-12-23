import SharpDenomStraightCocycle
import SharpDescentPoly

/-! Rationality and degree of the straightening polynomial. -/

noncomputable section
namespace Cyclic.Sharp.Vertical
open Coord
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} (G : Model d)
variable (χ : Z (count G 3))


theorem cross_rat {k : ℕ} {f : Vec d → Vec d → ℝ} (h : Cross (fun _ => 1) k f)
    {x y : Vec d} (hx : ∀ i, ∃ a : ℚ, x i = (a:ℝ)) (hy : ∀ i, ∃ a : ℚ, y i = (a:ℝ)) :
    ∃ a : ℚ, f x y = (a:ℝ) := by
  induction h with
  | zero => exact ⟨0,by simp⟩
  | pair i j =>
    obtain ⟨a,ha⟩ := hx i
    obtain ⟨b,hb⟩ := hy j
    exact ⟨a*b,by simp [ha,hb]⟩
  | left i _ ih =>
    obtain ⟨a,ha⟩ := hx i
    obtain ⟨b,hb⟩ := ih
    exact ⟨a*b,by simp [ha,hb]⟩
  | right i _ ih =>
    obtain ⟨a,ha⟩ := hy i
    obtain ⟨b,hb⟩ := ih
    exact ⟨a*b,by simp [ha,hb]⟩
  | scale r _ ih =>
    obtain ⟨a,ha⟩ := ih
    exact ⟨r*a,by simp [ha]⟩
  | add _ _ ih ig =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := ig
    exact ⟨a+b,by simp [ha,hb]⟩
  | mono _ _ ih => exact ih

theorem H_rational {x y : Horiz G} (hx : ∀ i, ∃ a : ℚ, x i = (a:ℝ))
    (hy : ∀ i, ∃ a : ℚ, y i = (a:ℝ)) : ∃ a : ℚ, H G χ x y = (a:ℝ) :=
  cross_rat (H_cross G χ) hx hy

theorem q_rational {x : Horiz G} (h : ∀ i, ∃ a : ℚ, x i = (a:ℝ)) :
    ∃ a : ℚ, q G χ x = (a:ℝ) := by
  have hn (i) : ∃ a : ℚ, (-x) i = (a:ℝ) := by
    obtain ⟨a,ha⟩ := h i
    exact ⟨-a,by simp [ha]⟩
  obtain ⟨a,ha⟩ := H_rational G χ h h
  obtain ⟨b,hb⟩ := H_rational G χ hn hn
  exact ⟨a/3+b/6,by simp [q,ha,hb]⟩

theorem six_q_integral {x : Horiz G} (h : integral x) :
    ∃ a : ℤ, 6*q G χ x = (a:ℝ) := by
  have hn : integral (-x) := by simpa only [zero_sub] using integral_zero.sub h
  obtain ⟨a,ha⟩ := H_integral G χ h h
  obtain ⟨b,hb⟩ := H_integral G χ hn hn
  exact ⟨2*a+b,by rw [q,ha,hb]; push_cast; ring⟩

theorem cross_bool {k m : ℕ} {f : Vec d → Vec d → ℝ} (h : Cross (fun _ => 1) k f)
    {x y : Vertex m → Vec d} (hx : ∀ i, BoolPoly 1 (fun v => x v i))
    (hy : ∀ i, BoolPoly 1 (fun v => y v i)) :
    BoolPoly k (fun v => f (x v) (y v)) := by
  induction h with
  | zero => exact BoolPoly.const _
  | pair i j => exact (hx i).mul (hy j)
  | left i _ ih => exact (hx i).mul ih
  | right i _ ih => exact (hy i).mul ih
  | scale _ _ ih => exact ih.scale _
  | add _ _ ih ig => exact ih.add ig
  | mono h _ ih => exact ih.weak h

theorem q_degree_of {m : ℕ} {x : Vertex m → Horiz G}
    (hx : ∀ i, BoolPoly 1 (fun v => x v i)) :
    BoolPoly 3 (fun v => q G χ (x v)) := by
  have hn (i) : BoolPoly 1 (fun v => (-x v) i) := by
    simpa only [Pi.neg_apply,neg_one_mul] using (hx i).scale (-1)
  have hd := cross_bool (H_cross G χ) hx hx
  have he := cross_bool (H_cross G χ) (x := fun u => -x u) (y := fun u => -x u) hn hn
  simpa only [q,div_eq_inv_mul] using (hd.scale (3:ℝ)⁻¹).add (he.scale (6:ℝ)⁻¹)

theorem q_degree {m : ℕ} (x : Horiz G) (h : Fin m → Horiz G) :
    BoolPoly 3 (fun v => q G χ (Coord.affine x h v)) := by
  apply q_degree_of
  intro i
  simpa only [Coord.affine,Gowers.vertex,Pi.add_apply,Finset.sum_apply]
    using! Lower.real_vertex (fun j => h j i) (x i)

theorem q_difference {m : ℕ} (x : Horiz G) (h : Fin m → Horiz G) (hm : 4 ≤ m) :
    ∑ u : Vertex m, (-1:ℝ)^(m+u.card) * q G χ (Coord.affine x h u) = 0 :=
  (q_degree G χ x h).alternating hm

#print axioms q_rational
#print axioms six_q_integral
#print axioms q_degree
#print axioms q_difference
end Cyclic.Sharp.Vertical
end
