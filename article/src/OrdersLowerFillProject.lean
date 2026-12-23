import OrdersLowerFillBase

/-! Each partial coordinate projection preserves the input bit box
and is additive. These are the vectors appearing at the joins. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Primitive
open Finset
open scoped Classical
set_option autoImplicit false
variable {b N : ℕ} {V : Type} [AddCommGroup V]

def axis (i : Fin b) : ℤ →+ L b :=
  AddMonoidHom.mk' (fun z => Pi.single i z) (by
    intro z w
    funext j
    by_cases h : j = i <;> simp [h])

lemma axis_apply (i : Fin b) (z : ℤ) (j : Fin b) :
    axis i z j = if j = i then z else 0 := by
  change (Pi.single i z : L b) j = _
  rw [Pi.single_apply]

lemma axis_box (i : Fin b) {z : ℤ} (hz : z.natAbs ≤ 2^N) : Box N (axis i z) := by
  intro j
  rw [axis_apply]
  split
  · exact hz
  · simp

lemma basis_box (i : Fin b) : Box N (axis i 1) := axis_box _ (by simp; exact Nat.one_le_pow N 2 (by decide))

def proj (s : Finset (Fin b)) (x : L b) : L b :=
  fun i => if i ∈ s then x i else 0

lemma proj_box (s : Finset (Fin b)) {x : L b} (hx : Box N x) :
    Box N (proj s x) := by
  intro i
  unfold proj
  split
  · exact hx i
  · simp

lemma proj_add (s : Finset (Fin b)) (x y : L b) :
    proj s (x+y) = proj s x + proj s y := by
  funext i
  by_cases h : i ∈ s <;> simp [proj,h]

@[simp] lemma proj_nil (x : L b) : proj ∅ x = 0 := by ext; simp [proj]
@[simp] lemma proj_full (x : L b) : proj univ x = x := by ext; simp [proj]

lemma proj_insert {s : Finset (Fin b)} {i : Fin b} (hi : i ∉ s) (x : L b) :
    proj (insert i s) x = axis i (x i) + proj s x := by
  funext j
  by_cases hj : j = i <;> simp [proj,axis_apply,hj,hi]

def restrict (i : Fin b) : Pair (L b) V →+ Pair ℤ V :=
  AddMonoidHom.mk' (fun C x y => C (axis i x) (axis i y)) (by intros; rfl)

@[simp] lemma restrict_apply (i : Fin b) (C : Pair (L b) V) (x y : ℤ) :
    restrict i C x y = C (axis i x) (axis i y) := rfl

lemma restrict_delta (i : Fin b) (f : L b → V) :
    restrict i (delta f) = delta (f ∘ axis i) := by
  ext x y
  simp [delta]

end Cyclic.Orders.Agreement.Primitive
end
