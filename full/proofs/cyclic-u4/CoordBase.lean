import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-!
# Explicit second-kind coordinates in degree at most three
The only input is an associative ordered polynomial multiplication law, with
integral products on integer inputs. Inversion, the filtration, and all the
geometric and metric properties are consequences.
-/
noncomputable section
namespace Cyclic.Coord

set_option autoImplicit false
abbrev Vec (d : ℕ) := Fin d → ℝ
variable {d : ℕ}

def integral (x : Vec d) : Prop := ∀ i, ∃ n : ℤ, x i = n

@[simp] lemma integral_zero : integral (0 : Vec d) := fun _ => ⟨0, by simp⟩

lemma integral.sub {x y : Vec d} (hx : integral x) (hy : integral y) :
    integral (x - y) := by
  intro i
  obtain ⟨a, ha⟩ := hx i
  obtain ⟨b, hb⟩ := hy i
  exact ⟨a - b, by simp [ha, hb]⟩

def axis (i : Fin d) (t : ℝ) : Vec d := fun j => if j = i then t else 0

@[simp] lemma axis_self (i : Fin d) (t : ℝ) : axis i t i = t := if_pos rfl

lemma axis_support {i j : Fin d} {t : ℝ} (h : axis i t j ≠ 0) : j = i := by
  by_contra ne
  exact h (if_neg ne)

lemma axis_int (i : Fin d) (t : ℤ) : integral (axis i t) := by
  intro j
  by_cases h : j = i
  · exact ⟨t, if_pos h⟩
  · exact ⟨0, by simp [axis, h]⟩

/-- Rational polynomials with at least one variable from each input in
each monomial, and with the indicated upper bound on weighted degree. -/
inductive Cross (w : Fin d → ℕ) : ℕ → (Vec d → Vec d → ℝ) → Prop
  | zero {k} : Cross w k (fun _ _ => 0)
  | pair (i j : Fin d) : Cross w (w i + w j) (fun x y => x i * y j)
  | left {k f} (i : Fin d) (hf : Cross w k f) :
      Cross w (w i + k) (fun x y => x i * f x y)
  | right {k f} (i : Fin d) (hf : Cross w k f) :
      Cross w (w i + k) (fun x y => y i * f x y)
  | scale {k f} (q : ℚ) (hf : Cross w k f) :
      Cross w k (fun x y => q * f x y)
  | add {k f g} (hf : Cross w k f) (hg : Cross w k g) :
      Cross w k (fun x y => f x y + g x y)
  | mono {k l f} (h : k ≤ l) (hf : Cross w k f) : Cross w l f

structure Model (d : ℕ) where
  w : Fin d → ℕ
  positive : ∀ i, 1 ≤ w i
  degree : ∀ i, w i ≤ 3
  sorted : Monotone w
  mul : Vec d → Vec d → Vec d
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  ordered : ∀ x y, (∀ i j, x i ≠ 0 → y j ≠ 0 → i ≤ j) → mul x y = x + y
  law : ∀ i, Cross w (w i) (fun x y => mul x y i - (x i + y i))
  mul_integral : ∀ {x y}, integral x → integral y → integral (mul x y)

namespace Model
variable (G : Model d)

/-- Coordinate subspace description of the filtration. -/
def level (j : ℕ) (x : Vec d) : Prop := ∀ i, G.w i < j → x i = 0

def Agree (j : ℕ) (x y : Vec d) : Prop := ∀ i, G.w i < j → x i = y i

lemma level_one (x : Vec d) : G.level 1 x :=
  fun i h => ((G.positive i).not_gt h).elim

lemma level_four {x : Vec d} (hx : G.level 4 x) : x = 0 :=
  funext fun i => hx i (Nat.lt_succ_of_le (G.degree i))

lemma level_zero (j : ℕ) : G.level j 0 := fun _ _ => rfl

lemma level_mono {x : Vec d} {i j} (h : i ≤ j) (hx : G.level j x) :
    G.level i x := fun k hk => hx k (hk.trans_le h)

lemma axis_level (i : Fin d) (t : ℝ) : G.level (G.w i) (axis i t) := by
  intro j hj
  exact if_neg (ne_of_apply_ne G.w hj.ne)

@[simp] lemma zero_mul (x : Vec d) : G.mul 0 x = x :=
  (G.ordered 0 x (by simp)).trans (zero_add x)

@[simp] lemma mul_zero (x : Vec d) : G.mul x 0 = x :=
  (G.ordered x 0 (by simp)).trans (add_zero x)

lemma mul_axis (i : Fin d) (s t : ℝ) : G.mul (axis i s) (axis i t) = axis i (s+t) := by
  rw [G.ordered _ _ (fun _ _ h k => le_of_eq ((axis_support h).trans (axis_support k).symm))]
  ext j
  by_cases hj : j = i <;> simp [axis, hj]

lemma cross_vanish {n : ℕ} {f} (hf : Cross G.w n f) {a b : ℕ} {x y : Vec d}
    (hx : G.level a x) (hy : G.level b y) (h : n < a + b) : f x y = 0 := by
  induction hf with
  | zero => rfl
  | pair i j =>
    by_cases hi : G.w i < a
    · simp [hx i hi]
    simp [hy j (by omega)]
  | left _ _ ih | right _ _ ih => simp [ih (by omega)]
  | scale _ _ ih => simp [ih h]
  | add _ _ ih ig => simp [ih h, ig h]
  | mono _ _ ih => exact ih (by omega)

lemma cross_congr {n : ℕ} {f} (hf : Cross G.w n f) {x x' y y' : Vec d}
    (hx : G.Agree n x x') (hy : G.Agree n y y') : f x y = f x' y' := by
  induction hf with
  | zero => rfl
  | pair i j =>
    simp only [hx i (by have := G.positive j; omega), hy j (by have := G.positive i; omega)]
  | @left k f i hf ih | @right k f i hf ih =>
    by_cases hk : k = 0
    · simp [G.cross_vanish hf (G.level_one x) (G.level_one y) (by omega),
        G.cross_vanish hf (G.level_one x') (G.level_one y') (by omega)]
    first
    | exact congrArg₂ (· * ·) (hx i (by omega))
        (ih (fun j hj => hx j (by omega)) (fun j hj => hy j (by omega)))
    | exact congrArg₂ (· * ·) (hy i (by omega))
        (ih (fun j hj => hx j (by omega)) (fun j hj => hy j (by omega)))
  | scale _ _ ih => simp only [ih hx hy]
  | add _ _ ih ig => simp only [ih hx hy, ig hx hy]
  | mono h _ ih => exact ih (fun j hj => hx j (hj.trans_le h)) (fun j hj => hy j (hj.trans_le h))

lemma mul_low {a b : ℕ} {x y : Vec d} (hx : G.level a x) (hy : G.level b y)
    (i : Fin d) (h : G.w i < a + b) : G.mul x y i = x i + y i :=
  sub_eq_zero.mp (G.cross_vanish (G.law i) hx hy h)

lemma mul_agree {n : ℕ} {x x' y y' : Vec d} (hx : G.Agree n x x')
    (hy : G.Agree n y y') : G.Agree n (G.mul x y) (G.mul x' y') := by
  intro i hi
  have h := G.cross_congr (G.law i) (fun j hj => hx j (hj.trans hi))
    (fun j hj => hy j (hj.trans hi))
  simpa only [hx i hi, hy i hi, sub_left_inj] using h

lemma level_mul {n : ℕ} {x y : Vec d} (hx : G.level n x) (hy : G.level n y) :
    G.level n (G.mul x y) := by
  intro i hi
  rw [G.mul_low hx hy i (by omega), hx i hi, hy i hi, add_zero]

/-- Solve x y = 0 by successively correcting each weight. -/
def solve (x : Vec d) : ℕ → Vec d
  | 0 => 0
  | n+1 => solve x n - G.mul x (solve x n)

def inv (x : Vec d) : Vec d := G.solve x 3

lemma solve_level (x : Vec d) (n : ℕ) : G.level (n+1) (G.mul x (G.solve x n)) := by
  induction n with
  | zero => exact G.level_one _
  | succ n ih =>
    have he : G.Agree (n+1) (G.solve x (n+1)) (G.solve x n) := by
      intro i hi
      simp only [solve, Pi.sub_apply, ih i hi, sub_zero]
    intro i hi
    have hc := G.cross_congr (G.law i) (x := x) (x' := x) (fun _ _ => rfl)
      (fun j hj => he j (by omega))
    rw [solve, Pi.sub_apply] at hc
    change G.mul x (G.solve x n - G.mul x (G.solve x n)) i = 0
    linarith

@[simp] lemma mul_inv (x : Vec d) : G.mul x (G.inv x) = 0 :=
  G.level_four (G.solve_level x 3)

@[simp] lemma inv_mul (x : Vec d) : G.mul (G.inv x) x = 0 := by
  calc
    _ = G.mul (G.mul (G.inv x) x) (G.mul (G.inv x) (G.inv (G.inv x))) := by simp
    _ = 0 := by rw [← G.assoc, G.assoc (G.inv x) x (G.inv x), G.mul_inv, G.mul_zero, G.mul_inv]

@[simp] lemma inv_mul_cancel (x y : Vec d) : G.mul (G.inv x) (G.mul x y) = y := by
  rw [← G.assoc, G.inv_mul, G.zero_mul]

@[simp] lemma mul_inv_cancel (x y : Vec d) : G.mul x (G.mul (G.inv x) y) = y := by
  rw [← G.assoc, G.mul_inv, G.zero_mul]

@[simp] lemma mul_inv_cancel_right (x y : Vec d) : G.mul (G.mul x y) (G.inv y) = x := by
  rw [G.assoc, G.mul_inv, G.mul_zero]

@[simp] lemma inv_mul_cancel_right (x y : Vec d) : G.mul (G.mul x (G.inv y)) y = x := by
  rw [G.assoc, G.inv_mul, G.mul_zero]

lemma inv_unique {x y : Vec d} (h : G.mul x y = 0) : G.inv x = y := by
  rw [← G.inv_mul_cancel x y, h, G.mul_zero]

@[simp] lemma inv_inv (x : Vec d) : G.inv (G.inv x) = x := G.inv_unique (G.inv_mul x)

@[simp] lemma inv_zero : G.inv 0 = 0 := G.inv_unique (G.zero_mul 0)

lemma inv_prod (x y : Vec d) : G.inv (G.mul x y) = G.mul (G.inv y) (G.inv x) := by
  apply G.inv_unique
  rw [G.assoc, G.mul_inv_cancel, G.mul_inv]

@[simp] lemma inv_axis (i : Fin d) (t : ℝ) : G.inv (axis i t) = axis i (-t) := by
  apply G.inv_unique
  rw [G.mul_axis, add_neg_cancel]
  ext j
  simp [axis]

lemma inv_integral {x : Vec d} (hx : integral x) : integral (G.inv x) := by
  suffices ∀ n, integral (G.solve x n) from this 3
  intro n
  induction n with
  | zero => exact integral_zero
  | succ n ih => exact ih.sub (G.mul_integral hx ih)

lemma level_inv {n : ℕ} {x : Vec d} (hx : G.level n x) : G.level n (G.inv x) := by
  intro i hi
  have h := G.mul_low hx (G.level_one (G.inv x)) i (by omega)
  simpa [hx i hi] using h.symm

def comm (x y : Vec d) := G.mul (G.mul x y) (G.inv (G.mul y x))

lemma level_comm {m n : ℕ} {x y : Vec d} (hx : G.level m x) (hy : G.level n y) :
    G.level (m+n) (G.comm x y) := by
  have hxy : G.Agree (m+n) (G.mul x y) (G.mul y x) := by
    intro i hi
    rw [G.mul_low hx hy i hi, G.mul_low hy hx i (by omega), add_comm]
  have h := G.mul_agree hxy (y := G.inv (G.mul y x)) (y' := G.inv (G.mul y x))
    (fun _ _ => rfl)
  rw [G.mul_inv] at h
  exact h

def EquivMod (x y : Vec d) : Prop := integral (G.mul (G.inv x) y)

variable {G}
@[refl] lemma EquivMod.refl (x : Vec d) : G.EquivMod x x := by
  simp [EquivMod]

lemma equiv_iff {x y : Vec d} : G.EquivMod x y ↔ ∃ a, integral a ∧ G.mul x a = y :=
  ⟨fun h => ⟨_, h, G.mul_inv_cancel _ _⟩, by
    rintro ⟨a, ha, rfl⟩
    simpa only [EquivMod, inv_mul_cancel]⟩

@[symm] lemma EquivMod.symm {x y : Vec d} (h : G.EquivMod x y) : G.EquivMod y x := by
  have hi := G.inv_integral h
  rw [inv_prod, inv_inv] at hi
  exact hi

lemma EquivMod.trans {x y z : Vec d} (h : G.EquivMod x y) (k : G.EquivMod y z) :
    G.EquivMod x z := by
  have hi := G.mul_integral h k
  rw [assoc, mul_inv_cancel] at hi
  exact hi

lemma EquivMod.mul_left {x y : Vec d} (h : G.EquivMod x y) (z : Vec d) :
    G.EquivMod (G.mul z x) (G.mul z y) := by
  obtain ⟨a, ha, rfl⟩ := equiv_iff.mp h
  exact equiv_iff.mpr ⟨_, ha, G.assoc _ _ _⟩

variable (G)
lemma equiv_mul {a : Vec d} (ha : integral a) (x : Vec d) : G.EquivMod x (G.mul x a) :=
  equiv_iff.mpr ⟨_, ha, rfl⟩

def pow (g : Vec d) : ℕ → Vec d
  | 0 => 0
  | n+1 => G.mul (pow g n) g

@[simp] lemma pow_zero (g : Vec d) : G.pow g 0 = 0 := rfl
@[simp] lemma pow_one (g : Vec d) : G.pow g 1 = g := G.zero_mul _
lemma pow_succ (g : Vec d) (n : ℕ) : G.pow g (n+1) = G.mul (G.pow g n) g := rfl

lemma pow_add (g : Vec d) (n m : ℕ) : G.pow g (n+m) = G.mul (G.pow g n) (G.pow g m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [← Nat.add_assoc, pow_succ, ih, G.assoc, G.pow_succ g m]

lemma pow_integral {g : Vec d} (h : integral g) (n : ℕ) : integral (G.pow g n) := by
  induction n with
  | zero => exact integral_zero
  | succ _ ih => exact G.mul_integral ih h

def Linear (N : ℕ) (g : Vec d) : Prop := integral (G.pow g N)
def orbit {N : ℕ} [NeZero N] (g : Vec d) (n : ZMod N) := G.pow g n.val

lemma Linear.periodic {G : Model d} {N : ℕ} {g : Vec d} (h : G.Linear N g) (n : ℕ) :
    G.EquivMod (G.pow g n) (G.pow g (n+N)) := by
  rw [pow_add]
  exact G.equiv_mul h _

/-- Both height conventions from the coordinate presentation. -/
def PresentationHeight (M : ℕ) : Prop :=
  ∀ i j k, |G.comm (axis i 1) (axis j 1) k| ≤ M

def bracket (i j k : Fin d) : ℝ :=
  deriv (fun t : ℝ => deriv (fun u : ℝ => G.comm (axis i t) (axis j u) k) 0) 0

def RatHeight (M : ℕ) (x : ℝ) : Prop :=
  ∃ q : ℚ, x = q ∧ q.num.natAbs ≤ M ∧ q.den ≤ M

def Rationality (M : ℕ) : Prop := ∀ i j k, RatHeight M (G.bracket i j k)

lemma comm_integral (i j : Fin d) : integral (G.comm (axis i 1) (axis j 1)) := by
  have ha (k : Fin d) : integral (axis k 1) := by simpa using axis_int k 1
  exact G.mul_integral (G.mul_integral (ha _) (ha _))
    (G.inv_integral (G.mul_integral (ha _) (ha _)))

end Model
#print axioms Model.level_comm
#print axioms Model.inv_integral
#print axioms Model.Linear.periodic
end Cyclic.Coord
