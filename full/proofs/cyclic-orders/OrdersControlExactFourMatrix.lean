import OrdersControlExactFourAction

/-! Simultaneous sparse action of an integral polynomial by shifts. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

namespace Primitive
open Gate.Compiler (Z)
open Row
open scoped Matrix
variable {r : ℕ} {Y : Type}

namespace Action
variable {S : Shape r Y} {f : Op r Y} (h : Action S f)

def act (S : Shape r Y) (f : Op r Y) (u : Vec r) (v : Col r Y) :=
  lower S u v (v last + f u v)

include h in
lemma act_add (u t : Vec r) (v : Col r Y) :
    act S f (u+t) v = act S f u (act S f t v) := by
  funext i
  cases i with
  | last =>
    simp only [act,lower]
    rw [h.cocycle _ _ _ (v last + f t v),add_assoc]
  | _ => simp only [act,lower,Pi.add_apply] <;> ring

def linear (u : Vec r) : Col r Y →ₗ[ℝ] Col r Y where
  toFun := act S f u
  map_add' v w := by
    funext i
    cases i <;> simp only [act,lower,Pi.add_apply] <;> try rw [h.plus]
    all_goals ring
  map_smul' c v := by
    funext i
    cases i <;> simp only [act,lower,Pi.smul_apply,smul_eq_mul,RingHom.id_apply] <;> try rw [h.scale]
    all_goals ring

variable [Fintype Y] [DecidableEq Y]
def mat (u : Vec r) := LinearMap.toMatrix' (h.linear u)

lemma eval (u : Vec r) (v : Col r Y) :
    h.mat u *ᵥ v = act S f u v := LinearMap.toMatrix'_mulVec _ _

lemma entry (u : Vec r) (i j) :
    h.mat u i j = act S f u (Pi.single j 1) i := LinearMap.toMatrix'_apply _ _ _

lemma mat_add (u v : Vec r) : h.mat (u+v) = h.mat u * h.mat v := by
  rw [mat,mat,mat,← LinearMap.toMatrix'_comp]
  exact congrArg LinearMap.toMatrix' (LinearMap.ext (h.act_add u v))

lemma mat_int {u : Vec r} (hu : Nil.integral u) (i j) : Z (h.mat u i j) := by
  let v : Col r Y := Pi.single j 1
  have hv (k) : Z (v k) := by
    rw [show v k = if k=j then 1 else 0 from Pi.single_apply ..]
    split; exact Z.one;exact Z.zero
  rw [entry]
  change Z (lower S u v (v last + f u v) i)
  cases i with
  | base => exact hv _
  | last => exact (hv _).add (h.lattice u v hu hv)
  | x i => exact (hv _).add (Z.mul (hu _) (hv _))
  | slot2 j =>
    rw [lower]
    repeat' first | apply Z.add | apply Z.mul | exact hu _ | exact hv _

lemma valid (u : Vec r) : S.pat.Valid 1 (fun _ => h.mat u) := by
  refine ⟨fun _ i j hij => ?_,fun _ _ _ _ _ => rfl⟩
  change ¬ S.edge i j at hij
  rw [entry,act]
  cases i with
  | base => rw [lower,Pi.single_apply]
  | last =>
    cases j <;> simp [Shape.edge,lower] at hij ⊢
    convert h.last_zero u using 2
    ext j; simp [Pi.single_apply]
  | x i =>
    cases j <;> simp [Shape.edge,lower,Pi.single_apply] at hij ⊢
  | slot2 i =>
    cases j with
    | x j =>
      simp only [Shape.edge,not_or] at hij
      simp [lower,Ne.symm hij.1,Ne.symm hij.2]
    | _ => simp [Shape.edge,lower,Pi.single_apply] at hij ⊢

lemma base_entry (u : Vec r) : h.mat u base base = 1 := by simp [entry,act,lower]
lemma letter_entry (u : Vec r) (i) : h.mat u (x i) base = u i := by simp [entry,act,lower]
lemma pair_entry (u : Vec r) (i) :
    h.mat u (slot2 i) base = u (S.l i) * u (S.rgt i) := by simp [entry,act,lower]
lemma last_entry (u : Vec r) :
    h.mat u last base = f u (Pi.single base 1) := by simp [entry,act,lower]

#print axioms mat_add
#print axioms valid
end Action
end Primitive
end Cyclic.Orders.NearFour.Exact
end
