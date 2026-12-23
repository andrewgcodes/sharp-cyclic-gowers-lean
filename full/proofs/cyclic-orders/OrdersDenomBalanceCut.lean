import OrdersBalanceDefs

/-! Quotient by all weights above the cut in second-kind coordinates.
The lower coordinates retain their original order, and the quotient
law is obtained by padding with zeros, multiplying, and projecting. -/
noncomputable section
namespace Cyclic.Orders.Nil.Balance.Trunc
open Finset
open scoped Classical
set_option autoImplicit false

variable {d : ℕ} (G : Model d) (k : ℕ)

abbrev Low := {i : Fin d // G.w i < k}
abbrev dim := Fintype.card (Low G k)
def order : Fin (dim G k) ≃o Low G k := Fintype.orderIsoFinOfCardEq _ rfl
def key (i : Fin (dim G k)) := (order G k i).val

lemma key_low (i : Fin (dim G k)) : G.w (key G k i) < k := (order G k i).property
lemma key_inj : Function.Injective (key G k) :=
  Subtype.val_injective.comp (order G k).injective
lemma key_mono : Monotone (key G k) := fun _ _ h => (order G k).monotone h
lemma key_le {i j : Fin (dim G k)} (h : key G k i ≤ key G k j) : i ≤ j :=
  (order G k).le_iff_le.mp h

lemma key_surj (i : Fin d) (hi : G.w i < k) : ∃ j, key G k j = i :=
  ⟨(order G k).symm ⟨i,hi⟩,by simp [key]⟩

def drop (x : Vec d) : Vec (dim G k) := fun i => x (key G k i)

def pad {α : Type} [Zero α] (x : Fin (dim G k) → α) : Fin d → α :=
  fun i => if hi : G.w i < k then x ((order G k).symm ⟨i,hi⟩) else 0

lemma pad_high {α : Type} [Zero α] (x : Fin (dim G k) → α) {i : Fin d} (hi : ¬ G.w i < k) :
    pad G k x i = 0 := dif_neg hi

@[simp] lemma pad_key {α : Type} [Zero α] (x : Fin (dim G k) → α) (i : Fin (dim G k)) :
    pad G k x (key G k i) = x i := by
  unfold pad
  rw [dif_pos (key_low G k i)]
  simp [key]

@[simp] lemma drop_pad (x : Vec (dim G k)) : drop G k (pad G k x) = x :=
  funext (pad_key G k x)

lemma pad_drop (x : Vec d) : G.Agree k (pad G k (drop G k x)) x := by
  intro i hi
  obtain ⟨i,rfl⟩ := key_surj G k i hi
  exact pad_key G k _ i

lemma drop_integral {x : Vec d} (hx : integral x) : integral (drop G k x) :=
  fun i => hx (key G k i)

lemma pad_integral {x : Vec (dim G k)} (hx : integral x) : integral (pad G k x) := by
  intro i
  by_cases hi : G.w i < k
  · obtain ⟨i,rfl⟩ := key_surj G k i hi
    rw [pad_key]
    exact hx i
  · exact ⟨0,by rw [pad_high G k x hi,Int.cast_zero]⟩

lemma pad_continuous : Continuous (pad G k (α := ℝ)) := by
  apply continuous_pi
  intro i
  by_cases hi : G.w i < k
  · obtain ⟨i,rfl⟩ := key_surj G k i hi
    simp only [pad_key]
    exact continuous_apply _
  · simp only [pad_high G k _ hi]
    exact continuous_const

def wt (i : Fin (dim G k)) := G.w (key G k i)
def prod (x y : Vec (dim G k)) := drop G k (G.mul (pad G k x) (pad G k y))

lemma project_mul (x y : Vec d) : prod G k (drop G k x) (drop G k y) = drop G k (G.mul x y) :=
  funext fun i => G.mul_agree (pad_drop G k x) (pad_drop G k y) _ (key_low G k i)

lemma associative (x y z : Vec (dim G k)) :
    prod G k (prod G k x y) z = prod G k x (prod G k y z) := by
  have h := congrArg (drop G k) (G.assoc (pad G k x) (pad G k y) (pad G k z))
  simpa only [← project_mul,drop_pad] using h

lemma ordered (x y : Vec (dim G k)) (h : ∀ i j, x i ≠ 0 → y j ≠ 0 → i ≤ j) :
    prod G k x y = x+y := by
  have ho : ∀ i j, pad G k x i ≠ 0 → pad G k y j ≠ 0 → i ≤ j := by
    intro i j hi hj
    have hx : G.w i < k := by_contra fun h => hi (pad_high G k x h)
    have hy : G.w j < k := by_contra fun h => hj (pad_high G k y h)
    obtain ⟨i,rfl⟩ := key_surj G k i hx
    obtain ⟨j,rfl⟩ := key_surj G k j hy
    rw [pad_key] at hi hj
    exact key_mono G k (h i j hi hj)
  rw [prod,G.ordered _ _ ho]
  funext i
  simp only [drop,Pi.add_apply,pad_key]

lemma pull_cross {j : ℕ} {f : Vec d → Vec d → ℝ} (h : Cross G.w j f) :
    Cross (wt G k) j (fun x y => f (pad G k x) (pad G k y)) := by
  induction h with
  | zero => exact .zero
  | pair i j =>
    by_cases hi : G.w i < k
    · obtain ⟨i,rfl⟩ := key_surj G k i hi
      by_cases hj : G.w j < k
      · obtain ⟨j,rfl⟩ := key_surj G k j hj
        simp only [pad_key]
        exact .pair i j
      · simp only [pad_high G k _ hj,mul_zero]; exact .zero
    · simp only [pad_high G k _ hi,zero_mul]; exact .zero
  | left i _ ih =>
    by_cases hi : G.w i < k
    · obtain ⟨i,rfl⟩ := key_surj G k i hi
      simp only [pad_key]
      exact ih.left i
    · simp only [pad_high G k _ hi,zero_mul]; exact .zero
  | right i _ ih =>
    by_cases hi : G.w i < k
    · obtain ⟨i,rfl⟩ := key_surj G k i hi
      simp only [pad_key]
      exact ih.right i
    · simp only [pad_high G k _ hi,zero_mul]; exact .zero
  | scale q _ ih => exact ih.scale q
  | add _ _ ih ig => exact ih.add ig
  | mono h _ ih => exact .mono h ih

def model : Model (dim G k) where
  step := k-1
  w := wt G k
  positive i := G.positive _
  degree i := Nat.le_sub_one_of_lt (key_low G k i)
  sorted := G.sorted.comp (key_mono G k)
  mul := prod G k
  assoc := associative G k
  ordered := ordered G k
  law i := by
    have h := pull_cross G k (G.law (key G k i))
    simp only [pad_key] at h
    exact h
  mul_integral hx hy := drop_integral G k (G.mul_integral (pad_integral G k hx)
    (pad_integral G k hy))

theorem model_degree : Cyclic.Orders.Nil.Balance.degree (model G k) (k-1) :=
  fun i => Nat.le_sub_one_of_lt (key_low G k i)

#print axioms model
#print axioms model_degree

end Cyclic.Orders.Nil.Balance.Trunc
end
