import DescentDefs

/-! Products of Heisenberg groups in ordered coordinates. All s-coordinates
come first, then all t-coordinates, then all central coordinates. -/
noncomputable section
namespace Cyclic.Descent.Group
open Coord Finset
set_option autoImplicit false

variable (I A : Type) [Fintype I] [Fintype A]

abbrev width := Fintype.card (I × A)
abbrev dim := width I A + (width I A + Fintype.card I)
abbrev Index := Fin (dim I A)

def layout : ((I × A) ⊕ (I × A) ⊕ I) ≃ Index I A :=
  (Equiv.sumCongr (Fintype.equivFin _)
    ((Equiv.sumCongr (Fintype.equivFin _) (Fintype.equivFin _)).trans finSumFinEquiv)).trans
      finSumFinEquiv

variable {I A}
def S (i : I) (a : A) : Index I A := layout I A (.inl (i,a))
def T (i : I) (a : A) : Index I A := layout I A (.inr (.inl (i,a)))
def Z (A : Type) [Fintype A] (i : I) : Index I A := layout I A (.inr (.inr i))

lemma casesIndex {P : Index I A → Prop}
    (hs : ∀ i a, P (S i a)) (ht : ∀ i a, P (T i a)) (hz : ∀ i, P (Z A i))
    (k : Index I A) : P k := by
  obtain ⟨x,rfl⟩ := (layout I A).surjective k
  rcases x with ⟨i,a⟩|⟨i,a⟩|i
  · exact hs i a
  · exact ht i a
  · exact hz i

lemma s_lt_t (i j : I) (a b : A) : S i a < T j b := by
  change ((Fintype.equivFin (I × A)) (i,a)).val <
    width I A + ((Fintype.equivFin (I × A)) (j,b)).val
  exact lt_of_lt_of_le (Fin.isLt _) (Nat.le_add_right _ _)

lemma t_inj (i : I) : Function.Injective (T (A := A) i) := by
  intro a b h
  simpa [T] using h

def wt (k : Index I A) : ℕ := if k.val < width I A + width I A then 1 else 2

@[simp] lemma wt_s (i : I) (a : A) : wt (S i a) = 1 := by
  apply if_pos
  exact lt_of_lt_of_le (Fin.isLt (Fintype.equivFin (I × A) (i,a))) (Nat.le_add_right _ _)

@[simp] lemma wt_t (i : I) (a : A) : wt (T i a) = 1 := by
  apply if_pos
  exact Nat.add_lt_add_left (Fin.isLt (Fintype.equivFin (I × A) (i,a))) _

@[simp] lemma wt_z (i : I) : wt (Z A i) = 2 := by
  apply if_neg
  change ¬ width I A + (width I A + (Fintype.equivFin I i).val) < _
  rw [← Nat.add_assoc]
  exact not_lt.mpr (Nat.le_add_right _ _)

def pack (s t : I → A → ℝ) (z : I → ℝ) : Vec (dim I A) :=
  fun k => Sum.elim (Function.uncurry s) (Sum.elim (Function.uncurry t) z)
    ((layout I A).symm k)

@[simp] lemma pack_s (s t : I → A → ℝ) (z : I → ℝ) (i : I) (a : A) :
    pack s t z (S i a) = s i a := by simp [pack,S]

@[simp] lemma pack_t (s t : I → A → ℝ) (z : I → ℝ) (i : I) (a : A) :
    pack s t z (T i a) = t i a := by simp [pack,T]

@[simp] lemma pack_z (s t : I → A → ℝ) (z : I → ℝ) (i : I) :
    pack s t z (Z A i) = z i := by simp [pack,Z]

def dot (x y : Vec (dim I A)) (i : I) := ∑ a : A, x (T i a) * y (S i a)

def prod (x y : Vec (dim I A)) : Vec (dim I A) :=
  x + y + pack (fun _ _ => 0) (fun _ _ => 0) (dot x y)

@[simp] lemma prod_s (x y : Vec (dim I A)) (i : I) (a : A) :
    prod x y (S i a) = x (S i a) + y (S i a) := by simp [prod]

@[simp] lemma prod_t (x y : Vec (dim I A)) (i : I) (a : A) :
    prod x y (T i a) = x (T i a) + y (T i a) := by simp [prod]

@[simp] lemma prod_z (x y : Vec (dim I A)) (i : I) :
    prod x y (Z A i) = x (Z A i) + y (Z A i) + dot x y i := by simp [prod]

lemma prod_assoc (x y z : Vec (dim I A)) : prod (prod x y) z = prod x (prod y z) := by
  funext k
  apply casesIndex _ _ _ k
  · intro i a; simp [add_assoc]
  · intro i a; simp [add_assoc]
  · intro i
    simp only [prod_z, dot, prod_s, prod_t, add_mul, mul_add, sum_add_distrib]
    abel

lemma prod_ordered (x y : Vec (dim I A))
    (h : ∀ i j, x i ≠ 0 → y j ≠ 0 → i ≤ j) : prod x y = x + y := by
  funext k
  apply casesIndex _ _ _ k
  · intro i a; simp
  · intro i a; simp
  · intro i
    rw [prod_z, Pi.add_apply, add_eq_left]
    apply sum_eq_zero
    intro a _
    by_cases hx : x (T i a) = 0
    · rw [hx,zero_mul]
    by_cases hy : y (S i a) = 0
    · rw [hy,mul_zero]
    exact ((s_lt_t i i a a).not_ge (h _ _ hx hy)).elim

lemma dot_cross (i : I) (s : Finset A) :
    Cross (wt (I := I) (A := A)) 2 (fun x y => ∑ a ∈ s, x (T i a) * y (S i a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Cross.zero (w := wt (I := I) (A := A)) (k := 2))
  | @insert a s ha ih =>
    have h : Cross wt 2 (fun x y => x (T i a) * y (S i a)) := by
      simpa using (Cross.pair (w := wt) (T i a) (S i a))
    simp only [sum_insert ha]
    exact h.add ih

lemma prod_law (k : Index I A) :
    Cross wt (wt k) (fun x y => prod x y k - (x k + y k)) := by
  apply casesIndex _ _ _ k
  · intro i a; simp only [prod_s,sub_self]; exact .zero
  · intro i a; simp only [prod_t,sub_self]; exact .zero
  · intro i
    simp only [prod_z,add_sub_cancel_left,wt_z]
    exact dot_cross i univ

lemma prod_integral {x y : Vec (dim I A)} (hx : integral x) (hy : integral y) :
    integral (prod x y) := by
  choose a ha using hx
  choose b hb using hy
  intro k
  apply casesIndex _ _ _ k
  · intro i c; exact ⟨a (S i c) + b (S i c), by simp [ha,hb]⟩
  · intro i c; exact ⟨a (T i c) + b (T i c), by simp [ha,hb]⟩
  · intro i
    exact ⟨a (Z A i) + b (Z A i) + ∑ c, a (T i c) * b (S i c), by simp [dot,ha,hb]⟩

variable (I A)
def model : Coord.Model (dim I A) where
  w := wt
  positive i := by unfold wt; split <;> decide
  degree i := by unfold wt; split <;> decide
  sorted := by
    intro i j hij
    rw [Fin.le_iff_val_le_val] at hij
    unfold wt
    split <;> split <;> omega
  mul := prod
  assoc := prod_assoc
  ordered := prod_ordered
  law := prod_law
  mul_integral := prod_integral


lemma degree (k : Index I A) : (model I A).w k ≤ 2 := by
  change wt k ≤ 2
  unfold wt
  split <;> decide

variable {I A}
lemma comm_eq (x y : Vec (dim I A)) :
    (model I A).comm x y = pack (fun _ _ => 0) (fun _ _ => 0)
      (fun i => dot x y i - dot y x i) := by
  let b : Vec (dim I A) := pack (fun _ _ => 0) (fun _ _ => 0) (fun i => dot x y i - dot y x i)
  have he : (model I A).mul x y = (model I A).mul b ((model I A).mul y x) := by
    change prod x y = prod b (prod y x)
    funext k
    apply casesIndex _ _ _ k
    · intro i a; simp [b,add_comm]
    · intro i a; simp [b,add_comm]
    · intro i
      have hd : dot b (prod y x) i = 0 := by simp [b,dot]
      rw [prod_z,prod_z b,prod_z,hd]
      simp only [b,pack_z]
      abel
  rw [Coord.Model.comm,he,Coord.Model.mul_inv_cancel_right]

lemma dot_axis (k l : Index I A) (i : I) :
    0 ≤ dot (axis k 1) (axis l 1) i ∧ dot (axis k 1) (axis l 1) i ≤ 1 := by
  unfold dot
  by_cases he : ∃ a : A, T i a = k
  · obtain ⟨a,rfl⟩ := he
    rw [sum_eq_single_of_mem a (mem_univ _)]
    · rw [axis_self, one_mul]
      unfold axis
      split <;> simp
    · intro b _ hb
      have h : T i b ≠ T i a := (t_inj i).ne hb
      simp [axis,h]
  · push Not at he
    simp [axis,he]

theorem presentationHeight (I A : Type) [Fintype I] [Fintype A] :
    (model I A).PresentationHeight 1 := by
  intro k l r
  rw [comm_eq, Nat.cast_one]
  apply casesIndex _ _ _ r
  · intro i a; simp
  · intro i a; simp
  · intro i
    rw [pack_z,abs_le]
    obtain ⟨h₁,h₂⟩ := dot_axis k l i
    obtain ⟨h₃,h₄⟩ := dot_axis l k i
    constructor <;> linarith

#print axioms model
#print axioms presentationHeight

end Cyclic.Descent.Group
