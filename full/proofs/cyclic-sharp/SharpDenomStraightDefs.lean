import SharpDenomVerticalPoly
import SharpCoordModeDefs

/-! A gauge change on the connected horizontal kernel, with no
coordinate reordering or new lattice choice. -/

noncomputable section
namespace Cyclic.Sharp.Vertical
open Coord
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} (G : Model d)
variable (χ : Z (count G 3))


def H (x y : Horiz G) : ℝ := pairing χ (F G x y)
def A (x y : Horiz G) : ℝ := H G χ x y - H G χ y x
def H₂ (x y : Horiz G) : ℝ := (H G χ x y + H G χ (-x) (-y))/2
def H₃ (x y : Horiz G) : ℝ := (H G χ x y - H G χ (-x) (-y))/2

def q (x : Horiz G) : ℝ := H G χ x x / 3 + H G χ (-x) (-x) / 6

def straightPhase (u : Horiz G) (l : Z (count G 2)) (t : Horiz G) : ℝ :=
  pairing l (C G u t) + H G χ u t + q G χ t

def straight (f : G.Space → ℂ) (χ : Z (count G 3)) (u : Horiz G)
    (l : Z (count G 2)) (t : Horiz G) : ℂ :=
  Gowers.e (straightPhase G χ u l t) * mode G f (u+t) l χ

def straightTwist (l : Z (count G 2)) (t n : Horiz G) : ℝ :=
  q G χ n - pairing l (C G t n) - A G χ t n / 2

theorem H_integral {x y : Horiz G} (hx : integral x) (hy : integral y) :
    ∃ a : ℤ, H G χ x y = (a:ℝ) :=
  pairing_whole χ (F_integral G hx hy)

theorem A_integral {x y : Horiz G} (hx : integral x) (hy : integral y) :
    ∃ a : ℤ, A G χ x y = (a:ℝ) := by
  obtain ⟨r,hr⟩ := H_integral G χ hx hy
  obtain ⟨s,hs⟩ := H_integral G χ hy hx
  exact ⟨r-s,by rw [A,hr,hs,Int.cast_sub]⟩

@[simp] theorem H_zero (x : Horiz G) : H G χ x 0 = 0 := by
  simp [H,F,s,part_other G 3 x (by decide)]

@[simp] theorem zero_H (x : Horiz G) : H G χ 0 x = 0 := by
  simp [H,F,s,part_other G 3 x (by decide)]

@[simp] theorem q_zero : q G χ 0 = 0 := by simp [q]

theorem H_cocycle (u t : Horiz G) {n : Horiz G} (hn : n ∈ kernel G χ) :
    H G χ u t + H G χ (u+t) n = H G χ t n + H G χ u (t+n) := by
  have h := (mem_kernel G χ n).mp hn (C G u t)
  rw [associator,map_sub,map_add,map_add,sub_eq_zero] at h
  exact h

theorem H_shift (u t : Horiz G) {n : Horiz G} (hn : n ∈ kernel G χ) :
    H G χ u (t+n) - H G χ u t - H G χ (u+t) n = -H G χ t n := by
  linarith only [H_cocycle G χ u t hn]

#print axioms A_integral
#print axioms H_cocycle
#print axioms H_shift
end Cyclic.Sharp.Vertical
end
