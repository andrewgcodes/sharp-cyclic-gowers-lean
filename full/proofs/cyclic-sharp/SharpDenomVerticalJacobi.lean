import SharpDenomVerticalLaw

/-! Jacobi on the graded layers, derived directly from associativity
of the model. This supplies the vanishing needed for a character kernel. -/

noncomputable section
namespace Cyclic.Sharp.Vertical
open Coord
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} (G : Model d)


@[simp] theorem D_zero (a : Horiz G) : D G a 0 = 0 := by
  rw [← Dlinear_apply,map_zero]

@[simp] theorem zero_D (x : Middle G) : D G 0 x = 0 := by
  rw [← Dlinear_apply,map_zero,LinearMap.zero_apply]

theorem D_sub (a : Horiz G) (x y : Middle G) : D G a (x-y) = D G a x - D G a y := by
  rw [← Dlinear_apply,map_sub,Dlinear_apply,Dlinear_apply]

theorem D_add (a : Horiz G) (x y : Middle G) : D G a (x+y) = D G a x + D G a y := by
  rw [← Dlinear_apply,map_add,Dlinear_apply,Dlinear_apply]

theorem C_skew (a b : Horiz G) : B G a b = -B G b a := by simp [B]

theorem C_alt (a : Horiz G) : B G a a = 0 := by simp [B]

/-- The cubic horizontal term is a primitive for the iterated bracket. -/
theorem associator (a b c : Horiz G) :
    D G c (C G a b) = F G a b + F G (a+b) c - (F G b c + F G a (b+c)) := by
  have h := congrArg (part G 3)
    (G.assoc (point G a 0 0) (point G b 0 0) (point G c 0 0))
  simp only [mul_point,part_three,D_zero,zero_add,add_zero,sub_zero] at h
  rw [← h]
  abel

theorem jacobi (a b c : Horiz G) :
    D G a (B G b c) + D G b (B G c a) + D G c (B G a b) = 0 := by
  simp only [B,D_sub,associator]
  rw [add_comm c b,add_comm c a,add_comm b a]
  abel

def pairing {m : ℕ} (χ : Z m) : Vec m →ₗ[ℝ] ℝ :=
  { toFun := fun x => ∑ i, (χ i:ℝ) * x i
    map_add' := by intro x y; simp [mul_add,Finset.sum_add_distrib]
    map_smul' := by intro c x; simp [Finset.mul_sum,mul_left_comm] }

def action (χ : Z (count G 3)) : Horiz G →ₗ[ℝ] Middle G →ₗ[ℝ] ℝ :=
  (LinearMap.llcomp ℝ (Middle G) (Top G) ℝ (pairing χ)).comp (Dlinear G)

theorem action_apply (χ : Z (count G 3)) (a : Horiz G) (x : Middle G) :
    action G χ a x = pairing χ (D G a x) := by
  change pairing χ (Dlinear G a x) = _
  rw [Dlinear_apply]

def kernel (χ : Z (count G 3)) := (action G χ).ker

theorem mem_kernel (χ : Z (count G 3)) (a : Horiz G) :
    a ∈ kernel G χ ↔ ∀ x, pairing χ (D G a x) = 0 := by
  rw [kernel,LinearMap.mem_ker]
  simp only [← action_apply]
  exact ⟨fun h x => DFunLike.congr_fun h x,fun h => LinearMap.ext h⟩

theorem kernel_connected (χ : Z (count G 3)) : IsConnected (kernel G χ : Set (Horiz G)) :=
  (kernel G χ).convex.isConnected ⟨0,(kernel G χ).zero_mem⟩

theorem kernel_closed (χ : Z (count G 3)) : IsClosed (kernel G χ : Set (Horiz G)) := by
  have he : (kernel G χ : Set (Horiz G)) =
      ⋂ x : Middle G, {a | (action G χ).flip x a = 0} := by
    ext a
    simp only [SetLike.mem_coe,mem_kernel,Set.mem_iInter,Set.mem_ofPred_eq,
      LinearMap.flip_apply,action_apply]
  rw [he]
  exact isClosed_iInter fun x =>
    isClosed_eq ((action G χ).flip x).continuous_of_finiteDimensional continuous_const

theorem jacobi_kernel (χ : Z (count G 3)) (n : Horiz G) {a b : Horiz G}
    (ha : a ∈ kernel G χ) (hb : b ∈ kernel G χ) :
    pairing χ (D G n (B G a b)) = 0 := by
  have hh := congrArg (pairing χ) (jacobi G a b n)
  rw [map_add,map_add,map_zero,(mem_kernel G χ a).mp ha,(mem_kernel G χ b).mp hb,
    zero_add,zero_add] at hh
  exact hh

#print axioms jacobi
#print axioms kernel_connected
#print axioms jacobi_kernel
end Cyclic.Sharp.Vertical
end
