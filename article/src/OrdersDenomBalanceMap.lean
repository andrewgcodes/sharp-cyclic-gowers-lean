import OrdersBalanceDefs
import OrdersDenomHaar
import OrdersControlNewton
import OrdersGowersHaarBool

/-! Images of integer curves under arbitrary filtered homomorphisms.
Uniformity of the polynomial structure on integer cubes suffices, so
there is no continuity assumption on the homomorphism. -/

noncomputable section
namespace Cyclic.Orders.Nil
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d e p : ℕ} {G : Model d} {H : Model e}

namespace IntegerCurve
open Period

lemma by_step {f g : ℤ → ℝ} (h0 : f 0 = g 0)
    (h : ∀ x, f (x+1) - f x = g (x+1) - g x) : ∀ x, f x = g x := by
  intro x
  induction x using Int.induction_on with
  | zero => exact h0
  | succ n ih => exact sub_left_inj.mp ((h n).trans (by rw [ih]))
  | pred n ih =>
    have he := h (-(n:ℤ)-1)
    rw [sub_add_cancel,ih] at he
    exact sub_right_inj.mp he

lemma constant {a : ℕ} {f : Vertex a → ℝ} (h : BoolPoly 0 f) (s t : Vertex a) :
    f s = f t := by
  induction h with
  | term u hu r => simp [mono,card_eq_zero.mp (Nat.eq_zero_of_le_zero hu)]
  | add _ _ ih ig => exact congrArg₂ (·+·) ih ig

lemma bin_rep {k : ℕ} {f : ℤ → ℝ}
    (h : ∀ x : ℤ, BoolPoly k (fun s : Vertex (k+1) => f (x+s.card))) :
    ∃ c : Fin (k+1) → ℝ, ∀ x : ℤ, f x = curve c x := by
  induction k generalizing f with
  | zero =>
    refine ⟨fun _ => f 0,?_⟩
    have he : ∀ x : ℤ, f x = f 0 := by
      apply by_step (g := fun _ => f 0) rfl
      intro x
      have h₁ := constant (h x) univ ∅
      simpa [sub_eq_zero] using h₁
    intro x
    simp [curve,he x]
  | succ k ih =>
    let g := fun x : ℤ => f (x+1) - f x
    have hg (x : ℤ) : BoolPoly k (fun s : Vertex (k+1) => g (x+s.card)) := by
      have hd := (Model.poly_faces (0 : Fin (k+1+1)) (h x)).2.2
      simpa only [Nat.add_sub_cancel,Model.upper_card,Model.lower_card,Nat.cast_add,
        Nat.cast_one,← add_assoc,g] using hd
    obtain ⟨b,hb⟩ := ih hg
    let c : Fin (k+1+1) → ℝ := Fin.cons (f 0) b
    refine ⟨c,by_step ?_ ?_⟩
    · rw [Int.cast_zero,curve,Fin.sum_univ_succ]
      simp [c]
    intro x
    have he := delta_curve c x
    rw [show Fin.tail c = b from Fin.tail_cons _ _,← hb x] at he
    rw [Int.cast_add,Int.cast_one]
    exact he.symm

lemma of_cubes {k : ℕ} {f : ℤ → ℝ}
    (h : ∀ x : ℤ, BoolPoly k (fun s : Vertex (k+1) => f (x+s.card))) :
    curveGrading.deg k f := by
  obtain ⟨c,hc⟩ := bin_rep h
  obtain ⟨q,hq,he⟩ := degree_curve c
  exact ⟨q,hq,fun x => (hc x).trans (he _)⟩

end IntegerCurve

theorem Model.Hom.curve (π : G.Hom H) {g : ℤ → Vec d} (hg : G.Curve g) :
    H.Curve (fun n => π.toFun (g n)) := by
  intro i
  apply IntegerCurve.of_cubes
  intro x
  have hc := (π.cube (hg.cube x (fun _ : Fin (H.w i+1) => (1:ℤ)))).boolPoly i
  simpa [affine] using hc

namespace Balance.Cycle
variable (g : Cycle G p) (π : G.Hom H)

def map : Cycle H p where
  path n := π.toFun (g.path n)
  curve := π.curve g.curve
  zero := by rw [g.zero,π.zero]
  periodic x y h := π.equiv (g.periodic x y h)

@[simp] theorem map_path (n : ℤ) : (g.map π).path n = π.toFun (g.path n) := rfl
@[simp] theorem map_rep [NeZero p] (x : ZMod p) :
    (g.map π).rep x = π.toFun (g.rep x) := rfl

theorem map_mean [NeZero p] (hc : Continuous π.toFun) (f : H.Readout) :
    (g.map π).mean f = g.mean (f.comp ⟨π.induced,π.continuous_induced hc⟩) := rfl

theorem map_mean_eq [NeZero p] {f : G.Readout} {h : H.Readout}
    (he : ∀ x, h (π.induced x) = f x) : (g.map π).mean h = g.mean f :=
  expect_congr rfl fun x _ => he (G.project (g.rep x))

#print axioms Model.Hom.curve
#print axioms map
end Balance.Cycle
end Cyclic.Orders.Nil
end
