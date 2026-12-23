import OrdersApexNearFourLaw
import OrdersApexNearFourCount
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Ordered coordinates, their matrix realization and exact tests
for the lattice, levels, cubes and integer polynomial curves. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Pattern
open Nil (Raw Model integral axis Vertex BoolPoly curveGrading)
open scoped Classical Matrix
set_option autoImplicit false
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Pattern ι) (m : ℕ) [NeZero m]
  {a : ℕ} {M N : Fin m → Matrix ι ι ℝ}

@[simp] theorem step : (P.model m).step = 3 := rfl

theorem valid_matrix (x : Vec (P.dim m)) : P.Valid m (P.matrix m x) :=
  P.valid_read m _

@[simp] theorem coords_matrix (x : Vec (P.dim m)) : P.coords m (P.matrix m x) = x := by
  rw [coords,matrix,pack_read,Raw.decode_encode]

theorem matrix_coords (hM : P.Valid m M) : P.matrix m (P.coords m M) = M := by
  rw [matrix,coords,Raw.encode_decode,P.read_pack m hM]

theorem matrix_inj : Function.Injective (P.matrix m) :=
  Function.LeftInverse.injective (P.coords_matrix m)

theorem matrix_mul (x y : Vec (P.dim m)) :
    P.matrix m ((P.model m).mul x y) = P.matrix m x * P.matrix m y := by
  unfold matrix model
  rw [Raw.encode_mul]
  exact P.read_join m _ _

theorem coords_mul (hM : P.Valid m M) (hN : P.Valid m N) :
    P.coords m (M*N) = (P.model m).mul (P.coords m M) (P.coords m N) := by
  apply P.matrix_inj m
  rw [P.matrix_coords m (hM.mul hN),matrix_mul,P.matrix_coords m hM,P.matrix_coords m hN]

@[simp] theorem matrix_zero : P.matrix m 0 = 1 := by
  funext t
  rw [matrix,Raw.encode_zero,read_zero]
  rfl

theorem matrix_inv (x : Vec (P.dim m)) (t : Fin m) :
    P.matrix m ((P.model m).inv x) t = (P.matrix m x t)⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  rw [← Pi.mul_apply,← P.matrix_mul,Model.inv_mul,P.matrix_zero]
  rfl

theorem matrix_key (x : Vec (P.dim m)) (t : Fin m) {i j : ι} (h : P.edge i j) :
    P.matrix m x t i j = (P.raw m).encode x (P.key m t i j h) := P.read_key m _ _ h

theorem matrix_integral (x : Vec (P.dim m)) :
    integral x ↔ ∀ t i j, ∃ z : ℤ, P.matrix m x t i j = (z:ℝ) := by
  constructor
  · exact fun hx => P.entry_integral m ((P.raw m).encode_integral hx)
  intro hx
  rw [← P.coords_matrix m x]
  exact (P.raw m).decode_integral (fun _ => hx _ _ _)

theorem coords_integral (h : ∀ t i j, ∃ z : ℤ, M t i j = (z:ℝ)) :
    integral (P.coords m M) :=
  (P.raw m).decode_integral (fun _ => h _ _ _)

theorem matrix_level (n : ℕ) (x : Vec (P.dim m)) :
    (P.model m).level n x ↔
      ∀ t i j, P.edge i j → P.wt i - P.wt j < n → P.matrix m x t i j = 0 := by
  rw [model,Raw.model_level,← Raw.encode_level_iff]
  constructor
  · intro hx t i j h hd
    rw [P.matrix_key m x t h]
    apply hx
    change P.weight m _ < n
    rwa [P.weight_key]
  intro hx
  unfold Raw.level
  refine P.keys m ?_
  intro t i j h hd
  change P.weight m _ < n at hd
  rw [P.weight_key] at hd
  rw [← P.matrix_key m x t h]
  exact hx t i j h hd

theorem matrix_cube (c : Vertex a → Vec (P.dim m)) :
    (P.model m).Cube c ↔ ∀ t i j, P.edge i j →
      BoolPoly (P.wt i - P.wt j) (fun w => P.matrix m (c w) t i j) := by
  rw [model,← Raw.encode_cube_iff]
  constructor
  · intro hc t i j h
    have he := hc (P.key m t i j h)
    change BoolPoly (P.weight m _) _ at he
    rw [P.weight_key] at he
    simp only [P.matrix_key m _ t h]
    exact he
  intro hc
  unfold Raw.Cube
  refine P.keys m ?_
  intro t i j h
  change BoolPoly (P.weight m _) _
  rw [P.weight_key]
  simpa only [P.matrix_key m _ t h] using hc t i j h

theorem coords_cube {M : Vertex a → Fin m → Matrix ι ι ℝ}
    (hv : ∀ w, P.Valid m (M w))
    (hp : ∀ t i j, P.edge i j → BoolPoly (P.wt i-P.wt j) (fun w => M w t i j)) :
    (P.model m).Cube (fun w => P.coords m (M w)) := by
  rw [P.matrix_cube]
  simpa only [fun w => P.matrix_coords m (hv w)] using hp

theorem matrix_curve (c : ℤ → Vec (P.dim m)) :
    (P.model m).Curve c ↔ ∀ t i j, P.edge i j →
      curveGrading.deg (P.wt i - P.wt j) (fun w => P.matrix m (c w) t i j) := by
  rw [model,← Raw.encode_curve_iff]
  constructor
  · intro hc t i j h
    have he := hc (P.key m t i j h)
    change curveGrading.deg (P.weight m _) _ at he
    rw [P.weight_key] at he
    simp only [P.matrix_key m _ t h]
    exact he
  intro hc
  unfold Raw.Curve
  refine P.keys m ?_
  intro t i j h
  change curveGrading.deg (P.weight m _) _
  rw [P.weight_key]
  simpa only [P.matrix_key m _ t h] using hc t i j h

theorem matrix_equiv (x y : Vec (P.dim m)) :
    (P.model m).EquivMod x y ↔ ∃ A : Fin m → Matrix ι ι ℝ, P.Valid m A ∧
      (∀ t i j, ∃ z : ℤ, A t i j = (z:ℝ)) ∧ P.matrix m x * A = P.matrix m y := by
  rw [Model.equiv_iff]
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,P.valid_matrix m z,(P.matrix_integral m z).mp hz,(P.matrix_mul m _ _).symm⟩
  rintro ⟨A,hA,ha,he⟩
  refine ⟨_,P.coords_integral m ha,P.matrix_inj m ?_⟩
  rwa [matrix_mul,P.matrix_coords m hA]

#print axioms matrix_mul
#print axioms matrix_integral
#print axioms matrix_level
#print axioms matrix_cube
#print axioms coords_cube
#print axioms matrix_curve
#print axioms matrix_equiv
end Cyclic.Orders.NearFour.Pattern
end
