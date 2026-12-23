import CoordGeometry
import SharpCoordExtDefs

/-! Weight coordinates of an actual ordered degree-three model.
The fibres use vertical factors on the right. -/

noncomputable section
namespace Cyclic.Sharp.Vertical
open Coord
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} (G : Model d)


abbrev Ix (k : ℕ) := {i : Fin d // G.w i = k}
def count (k : ℕ) := Fintype.card (Ix G k)
def place (k : ℕ) : Fin (count G k) ≃ Ix G k := (Fintype.equivFin _).symm

abbrev Horiz := Vec (count G 1)
abbrev Middle := Vec (count G 2)
abbrev Top := Vec (count G 3)

def lift (k : ℕ) : Vec (count G k) →ₗ[ℝ] Vec d where
  toFun x i := if h : G.w i = k then x ((place G k).symm ⟨i,h⟩) else 0
  map_add' x y := by funext i; by_cases h : G.w i = k <;> simp [h]
  map_smul' r x := by funext i; by_cases h : G.w i = k <;> simp [h]

def part (k : ℕ) : Vec d →ₗ[ℝ] Vec (count G k) :=
  LinearMap.funLeft ℝ ℝ (fun i => (place G k i).val)

theorem part_apply (k : ℕ) (x : Vec d) (i : Fin (count G k)) :
    part G k x i = x (place G k i).val := rfl

theorem lift_apply (k : ℕ) (x : Vec (count G k)) (i : Fin d) :
    lift G k x i = if h : G.w i = k then x ((place G k).symm ⟨i,h⟩) else 0 := rfl

theorem lift_at (k : ℕ) (x : Vec (count G k)) (i : Fin (count G k)) :
    lift G k x (place G k i).val = x i := by
  rw [lift_apply,dif_pos (place G k i).property]
  simp

theorem lift_off {k : ℕ} (x : Vec (count G k)) {i : Fin d} (h : G.w i ≠ k) :
    lift G k x i = 0 := dif_neg h

@[simp] theorem part_lift (k : ℕ) (x : Vec (count G k)) : part G k (lift G k x) = x :=
  funext fun i => lift_at _ _ _ i

theorem part_other (k : ℕ) {l : ℕ} (x : Vec (count G l)) (h : k ≠ l) :
    part G k (lift G l x) = 0 := by
  funext i
  exact lift_off G x (i := (place G k i).val) (by rw [(place G k i).property]; exact h)

theorem lift_part (k : ℕ) (x : Vec d) (i : Fin d) :
    lift G k (part G k x) i = if G.w i = k then x i else 0 := by
  rw [lift_apply]
  split
  next => rw [part_apply,Equiv.apply_symm_apply]
  next => rfl

def s (a : Horiz G) := lift G 1 a
def V (x : Middle G) (z : Top G) := lift G 2 x + lift G 3 z
def point (a : Horiz G) (x : Middle G) (z : Top G) := s G a + V G x z
def Q (a : Horiz G) (x : Torus (count G 2)) (z : Torus (count G 3)) :=
  G.project (point G a (Ext.rep x) (Ext.rep z))

def C (a b : Horiz G) := part G 2 (G.mul (s G a) (s G b))
def F (a b : Horiz G) := part G 3 (G.mul (s G a) (s G b))
def D (a : Horiz G) (x : Middle G) := -part G 3 (G.mul (lift G 2 x) (s G a))
def w₂ (a b : Horiz G) := -C G a b
def w₃ (a b : Horiz G) := -F G a b
def B (a b : Horiz G) := C G a b - C G b a

@[simp] theorem part_one (a : Horiz G) (x : Middle G) (z : Top G) :
    part G 1 (point G a x z) = a := by
  simp only [point,s,V,map_add,part_lift,part_other G 1 x (by decide),
    part_other G 1 z (by decide),add_zero]

@[simp] theorem part_two (a : Horiz G) (x : Middle G) (z : Top G) :
    part G 2 (point G a x z) = x := by
  simp only [point,s,V,map_add,part_lift,part_other G 2 a (by decide),
    part_other G 2 z (by decide),add_zero,zero_add]

@[simp] theorem part_three (a : Horiz G) (x : Middle G) (z : Top G) :
    part G 3 (point G a x z) = z := by
  simp only [point,s,V,map_add,part_lift,part_other G 3 a (by decide),
    part_other G 3 x (by decide),zero_add]

@[simp] theorem point_parts (g : Vec d) :
    point G (part G 1 g) (part G 2 g) (part G 3 g) = g := by
  funext i
  have h : G.w i = 1 ∨ G.w i = 2 ∨ G.w i = 3 := by
    have := G.positive i
    have := G.degree i
    omega
  rcases h with h|h|h <;> norm_num [point,s,V,lift_part,h]

theorem part_ext {x y : Vec d} (h₁ : part G 1 x = part G 1 y)
    (h₂ : part G 2 x = part G 2 y) (h₃ : part G 3 x = part G 3 y) : x = y := by
  rw [← point_parts G x,h₁,h₂,h₃,point_parts]

def split : Vec d ≃ₗ[ℝ] Horiz G × Middle G × Top G where
  toFun g := (part G 1 g,part G 2 g,part G 3 g)
  invFun u := point G u.1 u.2.1 u.2.2
  left_inv := point_parts G
  right_inv u := by simp
  map_add' x y := by simp
  map_smul' r x := by simp

#print axioms point_parts
#print axioms split
end Cyclic.Sharp.Vertical
end
