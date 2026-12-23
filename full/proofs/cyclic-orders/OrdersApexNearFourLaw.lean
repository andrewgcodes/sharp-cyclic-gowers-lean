import OrdersApexNearFourSlots

/-! Multiplication respects the identification between unmarked
positions because the marked entries form a two-sided ideal. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Pattern
open Finset
open Nil (Raw Cross integral axis)
open scoped Classical Matrix BigOperators
set_option autoImplicit false
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Pattern ι) (m : ℕ) [NeZero m]

theorem product (x y : Vec (P.dim m)) (t : Fin m) :
    P.read m x t * P.read m y t = 1 + P.strict m x t + P.strict m y t +
      P.strict m x t * P.strict m y t := by
  rw [read,read,mul_add,mul_one,add_mul,one_mul,← add_assoc]

theorem valid_product (x y : Vec (P.dim m)) :
    P.Valid m (P.read m x * P.read m y) := by
  constructor
  · intro t i j h
    rw [Pi.mul_apply,P.product,Matrix.add_apply,Matrix.add_apply,Matrix.add_apply,
      P.strict_off m x t h,P.strict_off m y t h,add_zero,add_zero,Matrix.one_apply,Matrix.mul_apply]
    suffices (∑ a, P.strict m x t i a * P.strict m y t a j) = 0 by rw [this,add_zero]
    apply sum_eq_zero
    intro a _
    by_cases hi : P.edge i a
    · rw [P.strict_off m y t (fun hj => h (P.trans hi hj)),mul_zero]
    rw [P.strict_off m x t hi,zero_mul]
  intro t u i j h
  rw [Pi.mul_apply,Pi.mul_apply,P.product,P.product]
  simp only [Matrix.add_apply,Matrix.mul_apply]
  rw [P.strict_shared m x t u h,P.strict_shared m y t u h]
  congr 1
  apply sum_congr rfl
  intro a _
  by_cases hi : P.edge i a
  · by_cases hj : P.edge a j
    · rw [P.strict_shared m x t u (fun ht => h (P.right ht hj)),
        P.strict_shared m y t u (fun ht => h (P.left hi ht))]
    rw [P.strict_off m y t hj,P.strict_off m y u hj,mul_zero,mul_zero]
  rw [P.strict_off m x t hi,P.strict_off m x u hi,zero_mul,zero_mul]

theorem Valid.mul {P : Pattern ι} {m : ℕ} [NeZero m] {A B : Fin m → Matrix ι ι ℝ}
    (hA : P.Valid m A) (hB : P.Valid m B) : P.Valid m (A * B) := by
  have h := P.valid_product m (P.pack m A) (P.pack m B)
  rwa [P.read_pack m hA,P.read_pack m hB] at h

def join (x y : Vec (P.dim m)) := P.pack m (P.read m x * P.read m y)

theorem read_join (x y : Vec (P.dim m)) :
    P.read m (P.join m x y) = P.read m x * P.read m y :=
  P.read_pack m (P.valid_product m x y)

theorem join_assoc (x y z : Vec (P.dim m)) :
    P.join m (P.join m x y) z = P.join m x (P.join m y z) := by
  apply P.read_inj m
  rw [read_join,read_join,read_join,read_join,mul_assoc]

lemma join_correction (x y : Vec (P.dim m)) (t : Fin m) {i j : ι} (h : P.edge i j) :
    P.join m x y (P.key m t i j h) -
      (x (P.key m t i j h) + y (P.key m t i j h)) =
      ∑ a, P.strict m x t i a * P.strict m y t a j := by
  rw [← P.read_key m (P.join m x y) t h,read_join,Pi.mul_apply,P.product,
    Matrix.add_apply,Matrix.add_apply,Matrix.add_apply,Matrix.one_apply,if_neg (P.ne h),
    zero_add,P.strict_key m x t h,P.strict_key m y t h,Matrix.mul_apply,add_sub_cancel_left]

theorem join_law (i : Fin (P.dim m)) :
    Cross (P.weight m) (P.weight m i) (fun x y => P.join m x y i - (x i + y i)) := by
  revert i
  refine P.keys m ?_
  intro t i j h
  simp_rw [P.join_correction m _ _ t h]
  refine Cyclic.Coord.Cross.sum fun a => ?_
  by_cases hi : P.edge i a
  · by_cases hj : P.edge a j
    · simp_rw [P.strict_key m _ t hi,P.strict_key m _ t hj]
      exact (Cyclic.Coord.Cross.pair _ _).mono (by
        rw [weight_key,weight_key,weight_key]
        have := P.drop hi
        have := P.drop hj
        omega)
    simp only [P.strict_off m _ t hj,mul_zero]
    exact .zero
  simp only [P.strict_off m _ t hi,zero_mul]
  exact .zero

lemma entry_integral {x : Vec (P.dim m)} (hx : integral x) (t : Fin m) (i j : ι) :
    ∃ n : ℤ, P.read m x t i j = (n:ℝ) := by
  by_cases h : P.edge i j
  · rw [P.read_key m x t h]
    exact hx _
  rw [P.read_off m x t h]
  exact ⟨if i=j then 1 else 0,by simp⟩

theorem join_integral {x y : Vec (P.dim m)} (hx : integral x) (hy : integral y) :
    integral (P.join m x y) := by
  intro u
  revert u
  refine P.keys m ?_
  intro t i j h
  rw [← P.read_key m (P.join m x y) t h,read_join,Pi.mul_apply,Matrix.mul_apply]
  choose u hu using fun a => P.entry_integral m hx t i a
  choose v hv using fun a => P.entry_integral m hy t a j
  exact ⟨∑ a, u a * v a,by simp only [Int.cast_sum,Int.cast_mul,hu,hv]⟩

omit [DecidableEq ι] in
def select (t u : Fin m) (i j : ι) (s : ℝ) :=
  if P.home m t i j = P.home m u i j then s else 0

lemma strict_axis (u t : Fin m) {i j : ι} (h : P.edge i j) (s : ℝ) :
    P.strict m (axis (P.key m u i j h) s) t =
      Matrix.single i j (P.select m t u i j s) := by
  ext a b
  by_cases ha : a = i
  · subst a
    by_cases hb : b = j
    · subst b
      rw [P.strict_key m _ _ h,axis,Matrix.single_apply_same]
      simp [select,P.key_eq_iff]
    simp [Ne.symm hb]
    by_cases g : P.edge i b
    · rw [P.strict_key m _ _ g,axis,if_neg (fun he => hb ((P.key_eq_iff m _ _ g h).mp he).2.2)]
    exact P.strict_off m _ _ g
  simp only [Matrix.single_apply,if_neg (show ¬ (i = a ∧ j = b) from fun h => ha h.1.symm)]
  by_cases g : P.edge a b
  · rw [P.strict_key m _ _ g,axis,if_neg (fun he => ha ((P.key_eq_iff m _ _ g h).mp he).2.1)]
  exact P.strict_off m _ _ g

lemma read_axis (u t : Fin m) {i j : ι} (h : P.edge i j) (s : ℝ) :
    P.read m (axis (P.key m u i j h) s) t =
      1 + Matrix.single i j (P.select m t u i j s) := by
  rw [read,P.strict_axis]

theorem join_axis (i : Fin (P.dim m)) (s t : ℝ) :
    P.join m (axis i s) (axis i t) = axis i (s+t) := by
  revert i
  refine P.keys m ?_
  intro u i j h
  apply P.read_inj m
  funext v
  rw [read_join,Pi.mul_apply,read_axis,read_axis,read_axis,mul_add,mul_one,add_mul,one_mul,
    Matrix.single_mul_single_of_ne _ _ _ _ (P.ne h).symm _,add_zero,add_assoc,← Matrix.single_add]
  simp only [select]
  split <;> simp

def raw : Raw (P.dim m) where
  step := 3
  w := P.weight m
  positive := P.keys m fun t _ _ h => by rw [weight_key]; have := P.drop h;omega
  degree := P.keys m fun t i _ h => by rw [weight_key];exact (Nat.sub_le _ _).trans (P.bound i)
  sorted := P.monotone m
  mul := P.join m
  assoc := P.join_assoc m
  axis_add := P.join_axis m
  law := P.join_law m
  mul_integral := P.join_integral m

abbrev model := (P.raw m).model
def matrix (x : Vec (P.dim m)) := P.read m ((P.raw m).encode x)
def coords (M : Fin m → Matrix ι ι ℝ) := (P.raw m).decode (P.pack m M)

#print axioms raw
#print axioms model
end Cyclic.Orders.NearFour.Pattern
end
