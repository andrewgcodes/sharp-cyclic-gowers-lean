import OrdersControlExactFourPattern

/-! Integer top polynomials are represented by their translation
differences. Sums share all lower coordinates. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

namespace Primitive
open Gate.Compiler (Z)
open Row
open scoped Matrix
variable {r : ℕ} {Y : Type}

abbrev Col (r : ℕ) (Y : Type) := Row r Y → ℝ
abbrev Op (r : ℕ) (Y : Type) := Vec r → Col r Y → ℝ

def lower (S : Shape r Y) (u : Vec r) (v : Col r Y) (h : ℝ) : Col r Y
  | base => v base
  | x i => v (x i) + u i * v base
  | slot2 j => v (slot2 j) + u (S.l j) * v (x (S.rgt j)) + u (S.rgt j) * v (x (S.l j)) +
      u (S.l j) * u (S.rgt j) * v base
  | last => h

structure Action (S : Shape r Y) (f : Op r Y) : Prop where
  zero : ∀ v, f 0 v = 0
  plus : ∀ u v w, f u (v+w) = f u v + f u w
  scale : ∀ u (c : ℝ) v, f u (c • v) = c * f u v
  cocycle : ∀ u t v h, f (u+t) v = f t v + f u (lower S t v h)
  last_zero : ∀ u, f u (Pi.single last 1) = 0
  lattice : ∀ u v, Nil.integral u → (∀ i, Z (v i)) → Z (f u v)

namespace Action
variable {S : Shape r Y} {f : Op r Y}

lemma sum {ι : Type} [Fintype ι] {U : ι → Op r Y} (hu : ∀ i, Action S (U i)) :
    Action S (fun x y => ∑ i, U i x y) where
  zero v := by simp only [fun i => (hu i).zero v,Finset.sum_const_zero]
  plus u v w := by simp only [fun i => (hu i).plus u v w,Finset.sum_add_distrib]
  scale u c v := by simp only [fun i => (hu i).scale u c v,Finset.mul_sum]
  cocycle u t v h := by simp only [fun i => (hu i).cocycle u t v h,Finset.sum_add_distrib]
  last_zero u := by simp only [fun i => (hu i).last_zero u,Finset.sum_const_zero]
  lattice u v ha hb := Z.sum fun i => (hu i).lattice u v ha hb

lemma times (hf : Action S f) {c : ℝ} (hc : Z c) : Action S (fun u v => c * f u v) where
  zero v := by rw [hf.zero,mul_zero]
  plus u v w := by rw [hf.plus,mul_add]
  scale u a v := by rw [hf.scale,mul_left_comm]
  cocycle u t v h := by rw [hf.cocycle u t v h,mul_add]
  last_zero u := by rw [hf.last_zero,mul_zero]
  lattice u v ha hb := hc.mul (hf.lattice u v ha hb)

end Action

def quadShape (r : ℕ) : Shape r Empty := ⟨Empty.elim,Empty.elim⟩
def cubicShape (r : ℕ) : Shape r (Fin r × Fin r) := ⟨Prod.fst,Prod.snd⟩

def pairOp (i j : Fin r) : Op r Empty := fun u v =>
  u i * v (x j) + u j * v (x i) + u i * u j * v base

lemma pair_action (i j : Fin r) : Action (quadShape r) (pairOp i j) where
  zero v := by simp [pairOp]
  plus u v w := by simp only [pairOp,Pi.add_apply];ring
  scale u c v := by simp only [pairOp,Pi.smul_apply,smul_eq_mul];ring
  cocycle u t v h := by simp only [pairOp,Pi.add_apply,lower];ring
  last_zero u := by simp [pairOp]
  lattice u v hu hv := ((Z.mul (hu i) (hv _)).add (Z.mul (hu j) (hv _))).add
    ((Z.mul (hu i) (hu j)).mul (hv _))

def tripleOp (i j k : Fin r) : Op r (Fin r × Fin r) := fun u v =>
  u i * v (slot2 (j,k)) + u j * v (slot2 (i,k)) + u k * v (slot2 (i,j)) +
  u i * u j * v (x k) + u i * u k * v (x j) + u j * u k * v (x i) +
  u i * u j * u k * v base

lemma triple_action (i j k : Fin r) : Action (cubicShape r) (tripleOp i j k) where
  zero v := by simp [tripleOp]
  plus u v w := by simp only [tripleOp,Pi.add_apply];ring
  scale u c v := by simp only [tripleOp,Pi.smul_apply,smul_eq_mul];ring
  cocycle u t v h := by simp only [tripleOp,Pi.add_apply,lower,cubicShape];ring
  last_zero u := by simp [tripleOp]
  lattice u v hu hv := by
    unfold tripleOp
    repeat' first | apply Z.add | apply Z.mul | exact hu _ | exact hv _

@[simp] lemma pair_val (i j : Fin r) (u : Vec r) :
    pairOp i j u (Pi.single base 1) = u i * u j := by simp [pairOp]
@[simp] lemma triple_val (i j k : Fin r) (u : Vec r) :
    tripleOp i j k u (Pi.single base 1) = u i * u j * u k := by simp [tripleOp]

#print axioms triple_action
#print axioms pair_action
end Primitive
end Cyclic.Orders.NearFour.Exact
end
