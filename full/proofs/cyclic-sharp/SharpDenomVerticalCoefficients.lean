import SharpDenomVerticalPoly
import SharpDenomVerticalMatrix

/-! At any integral horizontal shift the two corrections have
integer coefficients in the linear and binomial bases, respectively. -/

noncomputable section
namespace Cyclic.Sharp.Vertical
open Coord
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} (G : Model d)


open Coord.Resolution

theorem integral_sum {m : ℕ} {x y : Vec m} (hx : integral x) (hy : integral y) :
    integral (x+y) := by
  intro i
  obtain ⟨r,hr⟩ := hx i
  obtain ⟨s,hs⟩ := hy i
  exact ⟨r+s,by simp [hr,hs]⟩

theorem integer_linear {m : ℕ} {f : Vec m → ℝ} (h : Lin f)
    (hf : ∀ x, integral x → IsZ (f x)) :
    ∃ b : Z m, ∀ x, f x = dot (realZ b) x := by
  obtain ⟨u,hu⟩ := h
  have hi (i) : IsZ (u i) := by
    have hh := hf _ (integral_unit i)
    simpa only [hu,dot_axis,mul_one] using hh
  unfold IsZ at hi
  choose b hb using hi
  exact ⟨b,fun x => by rw [hu,show u = realZ b from funext hb]⟩

theorem integer_quadratic {m : ℕ} {f : Vec m → ℝ} (h : Quad f)
    (hf : ∀ x, integral x → IsZ (f x)) (hz : f 0 = 0) :
    ∃ (A : Sym2 (Fin m) → ℤ) (b : Z m), ∀ x, f x = ev (fun i => A i) (realZ b) 0 x := by
  have hb (i) : IsZ (first f i) := (hf _ (integral_unit i)).sub (hf _ integral_zero)
  have ha (u) : IsZ (second f u) := by
    induction u using Sym2.ind with
    | _ i j =>
      rw [second_apply]
      exact (((hf _ (integral_sum (integral_unit i) (integral_unit j))).sub
        (hf _ (integral_unit i))).sub (hf _ (integral_unit j))).add (hf _ integral_zero)
  unfold IsZ at ha hb
  choose A hA using ha
  choose b hB using hb
  refine ⟨A,b,fun x => ?_⟩
  have he := h.eval x
  rw [funext hA,funext hB,hz] at he
  exact he.symm

theorem w₂_integer {n : Horiz G} (hn : integral n) (i : Fin (count G 2)) :
    ∃ b : Z (count G 1), ∀ a, w₂ G a n i = dot (realZ b) a := by
  apply integer_linear (w₂_lin G n i)
  intro x hx
  exact IsZ.neg (C_integral G hx hn i)

theorem w₃_integer {n : Horiz G} (hn : integral n) (i : Fin (count G 3)) :
    ∃ (A : Sym2 (Fin (count G 1)) → ℤ) (b : Z (count G 1)),
      ∀ a, w₃ G a n i = ev (fun j => A j) (realZ b) 0 a := by
  apply integer_quadratic (w₃_quad G n i)
  · intro x hx
    exact IsZ.neg (F_integral G hx hn i)
  · simp [w₃,F,s,part_other G 3 n (by decide)]

#print axioms w₂_integer
#print axioms w₃_integer
end Cyclic.Sharp.Vertical
end
