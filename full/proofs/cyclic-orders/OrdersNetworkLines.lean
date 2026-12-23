import OrdersNetworkCharge
import OrdersCoordFactors
import OrdersPartnersKL

/-! Complementary divergences for ordered root and triple projections.
An injective observation in each repeated position contributes zero.
For separated words the equal-sign and opposite-sign positions give
a balanced two-colouring of the index set including the origin. -/

noncomputable section
namespace Cyclic.Orders
open Sharp Finset
open scoped Classical BigOperators
set_option autoImplicit false

namespace Charge
variable {I : Type} [Fintype I] {d m n : ℕ}
open Root (Index sign)

def colour (u v : Word d) (a : Index d) := decide (sign u a ≠ sign v a)

lemma colour_count (u v : Word d) :
    (univ.filter (fun a => colour u v a = true)).card = ((u \ v) ∪ (v \ u)).card := by
  have he : univ.filter (fun a => colour u v a = true) =
      ((u \ v) ∪ (v \ u)).image Fin.succ := by
    ext a
    rw [mem_filter]
    cases a using Fin.cases with
    | zero => simp [colour,sign]
    | succ j =>
      by_cases hj : j ∈ u <;> by_cases hk : j ∈ v <;>
        simp [colour,sign,mem_image,hj,hk]
  rw [he,card_image_of_injective _ (Fin.succ_injective d)]

lemma colour_balanced {u v : Word d} (h : apart u v) : Balanced (colour u v) := by
  have ht := colour_count u v
  have hn := card_filter_add_card_filter_not (s := univ) (fun a => colour u v a = true)
  rw [card_univ,Fintype.card_fin,ht] at hn
  intro a
  rw [Fintype.card_fin]
  rcases h with ⟨hl,hu⟩
  cases ha : colour u v a
  · rw [show univ.filter (fun b => false = colour u v b) =
        univ.filter (fun b => ¬colour u v b = true) by
      ext b
      simp only [mem_filter]
      cases colour u v b <;> simp]
    omega
  · rw [show univ.filter (fun b => true = colour u v b) =
        univ.filter (fun b => colour u v b = true) by
      ext b
      simp only [mem_filter]
      cases colour u v b <;> simp,ht]
    exact hu

lemma colour_pair {u v : Word d} {a b : Index d} (h : colour u v a ≠ colour u v b) :
    decide (sign u a = sign u b) ≠ decide (sign v a = sign v b) := by
  unfold colour at h
  revert h
  cases sign u a <;> cases sign u b <;> cases sign v a <;> cases sign v b <;> decide

abbrev Edge (d : ℕ) := Index d × Index d × Bool
abbrev Face (d : ℕ) := Index d × Index d × Index d

variable {H : Type} [AddCommGroup H]

def edgeMap (t : Edge d) : Params d H → Set (Params d H) :=
  if t.1 = t.2.1 then fun x => {x} else Root.F t.1 t.2.1 t.2.2

def faceMap (t : Face d) : Params d H → Set (Params d H) :=
  if t.1 = t.2.1 ∨ t.1 = t.2.2 ∨ t.2.1 = t.2.2 then fun x => {x} else Root.T t.1 t.2.1 t.2.2

variable [Fintype H]
variable (μ ν : Law (Params d H))

def loss (a b : Index d) (s : Bool) :=
  μ.KL ν - divAt μ ν (edgeMap (a,b,s))

def edge (a b : Index d) := loss μ ν a b true + loss μ ν a b false

def face (a b c : Index d) :=
  μ.KL ν - divAt μ ν (faceMap (a,b,c))

def gap (u v : Word d) := 2 * μ.KL ν - (divAt μ ν (slot u) + divAt μ ν (slot v))

variable {μ ν}

omit [AddCommGroup H] in
lemma singleton_div (h : sublaw μ ν) : divAt μ ν (fun x => ({x} : Set (Params d H))) = μ.KL ν := by
  apply le_antisymm (divAt_le h _)
  have he : divAt μ ν (fun x => x) ≤ divAt μ ν (fun x => ({x} : Set (Params d H))) :=
    divAt_mono h (fun x y h => Set.singleton_injective h)
  simpa only [divAt,Law.map_id] using he

lemma edge_diag (h : sublaw μ ν) (a : Index d) : edge μ ν a a = 0 := by
  simp [edge,loss,edgeMap,singleton_div h]

lemma face_diag (h : sublaw μ ν) (a b c : Index d) (hrep : a = b ∨ a = c ∨ b = c) :
    face μ ν a b c = 0 := by
  simp only [face,faceMap,if_pos hrep,singleton_div h,sub_self]

lemma face_nn (h : sublaw μ ν) (a b c : Index d) : 0 ≤ face μ ν a b c :=
  sub_nonneg.mpr (divAt_le h _)

lemma gap_nn (h : sublaw μ ν) (u v : Word d) : 0 ≤ gap μ ν u v := by
  rw [gap,two_mul]
  exact sub_nonneg.mpr (add_le_add (divAt_le h _) (divAt_le h _))

#print axioms colour_balanced
#print axioms edge_diag
end Charge
end Cyclic.Orders
end
