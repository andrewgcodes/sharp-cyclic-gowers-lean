import OrdersGowersHaarFaces

/-! The exact Boolean criterion for gluing opposite faces. Subtracting
the lower coordinates from the upper ones lowers degree by one. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open MeasureTheory Finset Filter
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {a d : ℕ} (G : Model d)


variable (i : Fin (a+1))

lemma poly_faces {k : ℕ} {f : Vertex (a+1) → ℝ} (h : BoolPoly k f) :
    BoolPoly k (fun w => f (lower i w)) ∧ BoolPoly k (fun w => f (upper i w)) ∧
    BoolPoly (k-1) (fun w => f (upper i w) - f (lower i w)) := by
  induction h with
  | term s hs r =>
    obtain ⟨s,rfl|rfl⟩ := face_cases i s
    · simp only [lower_card] at hs
      simp only [lower_mono,lower_upper_mono,sub_self]
      exact ⟨.term _ hs _,.term _ hs _,Coord.BoolPoly.const _⟩
    · rw [upper_card] at hs
      simp only [upper_lower_mono,upper_mono,show r * (0:ℝ) = 0 by simp,sub_zero]
      exact ⟨Coord.BoolPoly.const _,Coord.BoolPoly.term (k := k) s (by omega) r,
        Coord.BoolPoly.term (k := k-1) s (by omega) r⟩
  | @add f g _ _ ih jh =>
    refine ⟨ih.1.add jh.1,ih.2.1.add jh.2.1,?_⟩
    have he (w) : f (upper i w)+g (upper i w) - (f (lower i w)+g (lower i w)) =
        f (upper i w)-f (lower i w) + (g (upper i w)-g (lower i w)) := by abel
    simp only [he]
    exact ih.2.2.add jh.2.2

lemma poly_repeat {k : ℕ} {f : Vertex a → ℝ} (h : BoolPoly k f) :
    BoolPoly k (fun w => f (eraseAt i w)) := by
  induction h with
  | term s hs r =>
    simp only [eraseAt_mono]
    exact .term _ (by rwa [lower_card]) _
  | add _ _ ih jh => exact ih.add jh

lemma poly_upper {k : ℕ} (hk : 1 ≤ k) {f : Vertex a → ℝ} (h : BoolPoly (k-1) f) :
    BoolPoly k (fun w => if i ∈ w then f (eraseAt i w) else 0) := by
  induction h with
  | term s hs r =>
    have he (w : Vertex (a+1)) :
        (if i ∈ w then r * mono s (eraseAt i w) else 0) = r * mono (upper i s) w := by
      obtain ⟨w,rfl|rfl⟩ := face_cases i w
      · simp only [lower_omit,if_false,upper_lower_mono,show r * (0:ℝ) = 0 by simp]
      · rw [if_pos (upper_mem i _),eraseAt_upper,upper_mono]
    simp only [he]
    exact .term _ (by rw [upper_card]; omega) _
  | @add f g _ _ ih jh =>
    have he (w : Vertex (a+1)) : (if i ∈ w then f (eraseAt i w)+g (eraseAt i w) else 0) =
        (if i ∈ w then f (eraseAt i w) else 0) + (if i ∈ w then g (eraseAt i w) else 0) := by
      split <;> simp
    simp only [he]
    exact ih.add jh

lemma poly_glue {k : ℕ} (hk : 1 ≤ k) {f : Vertex (a+1) → ℝ}
    (hl : BoolPoly k (fun w => f (lower i w)))
    (hd : BoolPoly (k-1) (fun w => f (upper i w) - f (lower i w))) : BoolPoly k f := by
  have h := (poly_repeat i hl).add (poly_upper i hk hd)
  convert h using 1
  funext w
  obtain ⟨w,rfl|rfl⟩ := face_cases i w
  · simp
  · simp

theorem cube_faces_iff (c : Vertex (a+1) → Vec d) :
    G.Cube c ↔ G.Cube (c ∘ lower i) ∧
      ∀ j, BoolPoly (G.w j-1) (fun w => c (upper i w) j - c (lower i w) j) := by
  rw [G.cube_iff,G.cube_iff]
  exact ⟨fun h => ⟨fun j => (poly_faces i (h j)).1,fun j => (poly_faces i (h j)).2.2⟩,
    fun h j => poly_glue i (G.positive j) (h.1 j) (h.2 j)⟩

def Shifted (a : ℕ) (c : Vertex a → Vec d) : Prop :=
  ∀ j, BoolPoly (G.w j - 1) (fun w => c w j)

theorem cube_repeat {c : Vertex a → Vec d} (hc : G.Cube c) : G.Cube (c ∘ eraseAt i) :=
  (G.cube_iff _).mpr fun j => poly_repeat i (hc.boolPoly j)

theorem cube_lower {c : Vertex (a+1) → Vec d} (hc : G.Cube c) :
    G.Cube (c ∘ lower i) := ((G.cube_faces_iff i c).mp hc).1

theorem cube_upper {c : Vertex (a+1) → Vec d} (hc : G.Cube c) :
    G.Cube (c ∘ upper i) := (G.cube_iff _).mpr fun j => (poly_faces i (hc.boolPoly j)).2.1

theorem shifted_of_zero {c : Vertex (a+1) → Vec d} (hc : G.Cube c)
    (hz : ∀ w, c (lower i w) = 0) : G.Shifted a (c ∘ upper i) := by
  intro j
  simpa only [hz,Pi.zero_apply,sub_zero,Function.comp_apply] using ((G.cube_faces_iff i c).mp hc).2 j

theorem shift_faces {c : Vertex (a+1) → Vec d} (hc : G.Cube c) :
    G.Shifted a (fun w => G.mul (c (upper i w)) (G.inv (c (lower i w)))) := by
  have h := hc.mul (G.cube_repeat i (G.cube_lower i hc)).inv
  have he := G.shifted_of_zero i h (by intro w; simp)
  simpa only [Function.comp_def,eraseAt_upper] using he

#print axioms cube_faces_iff
#print axioms shift_faces

end Cyclic.Orders.Nil.Model
end
