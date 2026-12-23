import OrdersMomentsMixed

/-! A lower list may depend on the increments; it is not a subgroup.
The following local rules count additions at the fixed list for those
increments. Multiplication by unrestricted scalars is never required. -/
noncomputable section
namespace Cyclic.Orders.Moments
open Finset Cube
open scoped Classical BigOperators
set_option autoImplicit false

variable {e : ℕ} {H A I : Type} [AddCommGroup H] [AddCommGroup A]

structure Budget (A : Type) [AddCommGroup A] where
  holds : ℕ → A → Prop
  zero : holds 0 0
  mono : ∀ {n m a}, n ≤ m → holds n a → holds m a
  neg : ∀ {n a}, holds n a → holds n (-a)
  add : ∀ {n m a b}, holds n a → holds m b → holds (n+m) (a+b)

variable (Q : Budget A)

lemma Budget.sum {n : ℕ} (s : Finset I) (g : I → A) (h : ∀ i ∈ s, Q.holds n (g i)) :
    Q.holds (s.card*n) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Q.zero
  | @insert i s hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,add_mul,one_mul,add_comm (_ * n)]
    exact Q.add (h i (mem_insert_self _ _)) (ih (fun j hj => h j (mem_insert_of_mem hj)))

lemma Budget.sign {n : ℕ} {a : A} (h : Q.holds n a) (d : ℕ) :
    Q.holds n (((-1:ℤ)^d) • a) := by
  induction d with
  | zero => simpa using h
  | succ d ih => simpa only [pow_succ,mul_neg_one,neg_smul] using Q.neg ih

lemma Budget.alt {n : ℕ} (g : Word e → A) (h : ∀ i, Q.holds n (g i)) :
    Q.holds (2^e*n) (signed univ g) := by
  unfold signed
  rw [powerset_univ]
  have he : (univ : Finset (Word e)).card = 2^e := by simp [Word,Fintype.card_finset]
  rw [← he]
  exact Q.sum _ _ fun i _ => Q.sign (h i) _

def subsum (h : Fin e → H) (x : H) := ∃ s : Word e, x = ∑ j ∈ s, h j

def localDefects (h : Fin e → H) (B : (Fin e → H) → A) :=
  ∀ (m : Fin e → H), (∀ j, subsum h (m j)) → ∀ i, ∀ s : Word e, ∀ j ∉ s,
    Q.holds 1 (B (Function.update m i (h j + ∑ l ∈ s, h l)) -
      (B (Function.update m i (h j)) + B (Function.update m i (∑ l ∈ s, h l))))

def vanishes (B : (Fin e → H) → A) :=
  ∀ m : Fin e → H, ∀ i, m i = 0 → B m = 0

def symm (B : (Fin e → H) → A) :=
  ∀ h : Fin e → H, ∀ r : Fin e → Fin e, Function.Bijective r → B (h ∘ r) = B h

lemma Budget.one_slot {B : (Fin e → H) → A} {h : Fin e → H}
    (hz : vanishes B) (hb : localDefects Q h B)
    (m : Fin e → H) (hm : ∀ j, subsum h (m j)) (i : Fin e) (s : Word e) :
    Q.holds s.card (B (Function.update m i (∑ j ∈ s, h j)) -
      ∑ j ∈ s, B (Function.update m i (h j))) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty,hz _ i (Function.update_self _ _ _),sub_zero,card_empty]
    exact Q.zero
  | @insert j s hj ih =>
    rw [card_insert_of_notMem hj,add_comm _ 1,sum_insert hj,sum_insert hj]
    have he := Q.add (hb m hm i s j hj) ih
    convert he using 1
    abel

lemma subsum_mask (h : Fin e → H) (s : Word e) (j : Fin e) : subsum h (if j ∈ s then h j else 0) := by
  by_cases hj : j ∈ s
  · exact ⟨{j},by simp [hj]⟩
  · exact ⟨∅,by simp [hj]⟩

def partialInput (h : Fin e → H) (s : Fin e → Word e) (d : Word e) (r : Fin e → Fin e) (i : Fin e) :=
  if i ∈ d then if r i ∈ s i then h (r i) else 0 else ∑ j ∈ s i, h j

def choices (d : Word e) := univ.filter fun r : Fin e → Fin e => ∀ j ∉ d, r j = j

lemma choices_card (d : Word e) : (choices d).card ≤ e^e := by
  simpa [Fintype.card_fun] using card_le_univ (choices d)

lemma choices_insert {i : Fin e} {d : Word e} (hi : i ∉ d) (g : (Fin e → Fin e) → A) :
    (∑ r ∈ choices (insert i d), g r) =
    ∑ r ∈ choices d, ∑ j, g (Function.update r i j) := by
  symm
  rw [← sum_product']
  refine sum_bij (fun p _ => Function.update p.1 i p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨r,j⟩ hp
    have hr := (mem_filter.mp (mem_product.mp hp).1).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro l hl
    have hli : l ≠ i := fun e => hl (e ▸ mem_insert_self _ _)
    exact (Function.update_of_ne hli _ _).trans (hr l (fun e => hl (mem_insert_of_mem e)))
  · rintro ⟨r,j⟩ hp ⟨r',j'⟩ hp' he
    have hr := (mem_filter.mp (mem_product.mp hp).1).2
    have hr' := (mem_filter.mp (mem_product.mp hp').1).2
    apply Prod.ext
    · funext l
      by_cases hli : l = i
      · subst l
        exact (hr i hi).trans (hr' i hi).symm
      · simpa [hli] using congrFun he l
    · simpa using congrFun he i
  · intro r hr
    refine ⟨(Function.update r i i,r i),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,
      mem_univ _⟩,by simp⟩
    intro l hl
    by_cases hli : l = i
    · simp [hli]
    · exact (Function.update_of_ne hli _ _).trans ((mem_filter.mp hr).2 l (by simp [hli,hl]))

#print axioms choices_insert
end Cyclic.Orders.Moments
end
