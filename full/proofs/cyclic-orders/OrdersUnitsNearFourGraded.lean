import OrdersUnitsNearFourShape

/-! Every matrix entry has filtered degree at most the weight gap.
In particular the proof applies to Boolean cubes and to univariate
or multivariate polynomial parameterizations. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Gate.Compiler
open scoped Classical Matrix
set_option autoImplicit false
variable {r s : ℕ} {Ω : Type} (D : Nil.Grading Ω) {u : Ω → Vec (r+1)}
  (h : ∀ i, D.deg 1 (fun t => u t i))

include h in
lemma step_degree (i : Fin (r+1)) : D.deg 1 (fun t => step (u t) i) := by
  by_cases hi : i = 0
  · simp only [hi,step_zero];exact D.const _
  simp only [step,if_neg hi]
  exact h _

include h in
lemma inc_degree (a : Quad r) (x : Vec (r+1)) {k : ℕ}
    (hk : 1 ≤ k) (hx : k < 2 → x 0 = 0) : D.deg k (fun t => inc a (u t) x) := by
  let f := fun i j t => a i j * (step (u t) i * x j + step (u t) j * x i +
    step (u t) i * step (u t) j * x 0)
  change D.deg k (fun t => ∑ i, ∑ j, f i j t)
  apply D.sum (f := fun i t => ∑ j, f i j t)
  intro i _
  apply D.sum (f := f i)
  intro j _
  dsimp only [f]
  apply D.scale
  apply D.add
  · apply D.mono hk
    exact D.add (D.mul (step_degree D h i) (D.const (k:=0) (x j)))
      (D.mul (step_degree D h j) (D.const (k:=0) (x i)))
  by_cases ht : k < 2
  · simp only [hx ht,mul_zero]
    exact D.const 0
  exact D.mono (not_lt.mp ht) (D.mul (D.mul (step_degree D h i) (step_degree D h j))
    (D.const (k:=0) (x 0)))

namespace Plan
variable (A : Plan r s)

include h in
lemma change_degree (x : Vec (r+1)) {k : ℕ} (hk : 1 ≤ k) (hx : k < 2 → x 0 = 0) :
    D.deg k (fun t => A.change (u t) x) :=
  D.add (inc_degree D h A.P _ hk hx)
    (D.sum (f := fun i t => A.U i * inc (A.J i) (u t) x)
      (fun i _ => D.scale _ (inc_degree D h (A.J i) x hk hx)))

include h in
lemma last_degree (j : Letter (r+1) s) (hj : j.wt < 3) :
    D.deg (3-j.wt) (fun t => A.mat (u t) .last j) := by
  let v : Col r s := Pi.single j 1
  simp only [mat_entry,act]
  apply D.add
  · apply D.add (D.const _)
    by_cases ht : 2 ≤ j.wt
    · have hx : X v = 0 := X_single ht
      change D.deg _ (fun t => u t 0 * (A.total v + A.change (u t) (X v)))
      simp only [hx,A.change_zero_arg,add_zero]
      exact D.mono (by omega : 1 ≤ 3-j.wt) (D.mul (h 0) (D.const (k:=0) _))
    rw [show 3-j.wt = 1+(2-j.wt) by omega]
    exact D.mul (h 0) (D.add (D.const _) (A.change_degree D h (X v) (by omega)
      (fun hh => X_single_base (by omega))))
  exact A.change_degree D h (T v) (by omega) (fun hh => T_single_base (by omega))

include h in
theorem mat_graded (i j : Letter (r+1) s) :
    D.deg (i.wt-j.wt) (fun t => A.mat (u t) i j) := by
  by_cases he : Letter.edge i j
  case neg =>
    have e (t : Ω) : A.mat (u t) i j = if i=j then 1 else 0 :=
      (A.valid _).off 0 _ _ he
    simp only [e]
    exact D.const _
  have hd : j.wt < i.wt := (shear _ _).drop he
  cases i with
  | base => simp [Letter.wt] at hd
  | x i =>
    cases j <;> simp [Letter.edge] at he
    simp only [mat_x_base]
    exact h i
  | y i =>
    change j.wt < 2 at hd
    change D.deg (2-j.wt) _
    simp only [mat_entry,act]
    exact D.add (D.const _) (inc_degree D h (A.J i) _ (by omega)
      (fun hh => X_single_base (by omega)))
  | pair i l =>
    cases j <;> simp [Letter.edge] at he
    · simp only [mat_pair_base]
      exact D.mul (h i) (h l)
    · simp only [mat_pair_x]
      apply D.add
      · split
        · exact h l
        exact D.const _
      split
      · exact h i
      exact D.const _
  | last => exact A.last_degree D h j hd

def hom : ShearHom (r+1) s where
  B := A.mat
  zero := A.mat_zero
  add := A.mat_add
  valid := A.valid
  lattice := A.mat_integral
  graded := fun D _ hu => A.mat_graded D hu
  x_base := A.mat_x_base
  pair_base := A.mat_pair_base
  pair_x := A.mat_pair_x

#print axioms hom
end Plan
end Cyclic.Orders.NearFour.Gate.Compiler
end
