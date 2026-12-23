import OrdersShortAgreementDefs

noncomputable section
namespace Cyclic.Orders.Agreement
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H X : Type} [AddCommGroup H] [AddCommGroup X] {e k L n m : ℕ}

variable {S U : Finset H} {x y : H}

namespace Span

theorem nil : Span S n 0 := zero.mono (Nat.zero_le _)

theorem sub (hx : Span S n x) (hy : Span S m y) : Span S (n+m) (x-y) := by
  rw [sub_eq_add_neg];exact hx.add hy.neg

theorem transfer (hx : Span S n x) {φ : H →+ X} {T : Finset X}
    (h : ∀ a ∈ S, Span T m (φ a)) : Span T (n*m) (φ x) := by
  induction hx with
  | zero => rw [map_zero];exact nil
  | atom ha => rw [one_mul];exact h _ ha
  | add _ _ ih ig => rw [add_mul,map_add];exact ih.add ig
  | neg _ ih => rw [map_neg];exact ih.neg
  | mono _ he ih => exact ih.mono (Nat.mul_le_mul_right _ he)

theorem bind (hx : Span S n x) (h : ∀ a ∈ S, Span U m a) : Span U (n*m) x :=
  hx.transfer (φ := AddMonoidHom.id _) h

theorem enlarge (hx : Span S n x) (h : S ⊆ U) : Span U n x := by
  simpa only [mul_one] using hx.bind (fun a ha => atom (h ha))

theorem smul (hx : Span S n x) (k : ℕ) : Span S (k*n) (k • x) := by
  induction k with
  | zero => rw [zero_smul];exact nil
  | succ k ih => rw [Nat.succ_mul,succ_nsmul];exact ih.add hx

theorem zsmul (hx : Span S n x) (z : ℤ) : Span S (z.natAbs*n) (z • x) := by
  cases z with
  | ofNat z => simpa using hx.smul z
  | negSucc z => simpa using (hx.smul (z+1)).neg

theorem sum {ι : Type} {s : Finset ι} {f : ι → H} (h : ∀ i ∈ s, Span S n (f i)) :
    Span S (s.card*n) (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty];exact nil
  | @insert i s hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.succ_mul,add_comm (s.card*n)]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem lift (hx : Span S n x) {φ : X →+ H} {T : Finset X}
    (h : ∀ a ∈ S, ∃ t ∈ T, φ t = a) : ∃ t, Span T n t ∧ φ t = x := by
  induction hx with
  | zero => exact ⟨0,nil,map_zero _⟩
  | atom ha =>
    obtain ⟨t,ht,he⟩ := h _ ha
    exact ⟨t,atom ht,he⟩
  | add _ _ ih ig =>
    obtain ⟨t,ht,rfl⟩ := ih
    obtain ⟨u,hu,rfl⟩ := ig
    exact ⟨_,ht.add hu,map_add _ _ _⟩
  | neg _ ih =>
    obtain ⟨t,ht,rfl⟩ := ih
    exact ⟨_,ht.neg,map_neg _ _⟩
  | mono _ he ih =>
    obtain ⟨t,ht,rfl⟩ := ih
    exact ⟨_,ht.mono he,rfl⟩

theorem destr (hx : Span S n x) {ι : Type} [Fintype ι] (f : ι → H)
    (h : ∀ a ∈ S, ∃ i, f i = a) :
    ∃ z : ι → ℤ, (∀ i, |z i| ≤ (n:ℤ)) ∧ x = ∑ i, z i • f i := by
  induction hx with
  | zero => exact ⟨0,by simp,by simp⟩
  | atom ha =>
    obtain ⟨i,rfl⟩ := h _ ha
    refine ⟨Pi.single i 1,fun j => ?_,?_⟩
    · by_cases h : j = i <;> simp [h]
    · simp [Pi.single_apply,ite_smul]
  | add _ _ ih ig =>
    obtain ⟨z,hz,rfl⟩ := ih
    obtain ⟨v,hv,rfl⟩ := ig
    exact ⟨z+v,fun i => by rw [Pi.add_apply,Nat.cast_add];exact
      (abs_add_le _ _).trans (add_le_add (hz i) (hv i)), by simp [add_smul,sum_add_distrib]⟩
  | neg _ ih =>
    obtain ⟨z,hz,rfl⟩ := ih
    exact ⟨-z,by simpa using hz,by simp⟩
  | mono _ he ih =>
    obtain ⟨z,hz,rfl⟩ := ih
    exact ⟨z,fun i => (hz i).trans (by exact_mod_cast he),rfl⟩

end Span

lemma mem_letters : x ∈ letters S ↔ x = 0 ∨ x ∈ S ∨ -x ∈ S := by
  simp [letters,neg_eq_iff_eq_neg]

lemma forms_add (hx : x ∈ forms S n) (hy : y ∈ forms S m) : x+y ∈ forms S (n+m) := by
  induction n generalizing x with
  | zero => simp [forms] at hx; simpa [hx] using hy
  | succ n ih =>
    obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,hb⟩ := mem_product.mp h
    rw [Nat.succ_add,forms]
    exact mem_image.mpr ⟨(a,b+y),mem_product.mpr ⟨ha,ih hb⟩,(add_assoc a b y).symm⟩

lemma forms_neg (hx : x ∈ forms S n) : -x ∈ forms S n := by
  induction n generalizing x with
  | zero => simpa [forms] using hx
  | succ n ih =>
    obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,hb⟩ := mem_product.mp h
    have hn : -a ∈ letters S := by
      rw [mem_letters] at ha ⊢
      simp only [neg_neg,neg_eq_zero]
      tauto
    rw [forms]
    exact mem_image.mpr ⟨(-a,-b),mem_product.mpr ⟨hn,ih hb⟩,(neg_add a b).symm⟩

lemma forms_mono (hx : x ∈ forms S n) (h : n ≤ m) : x ∈ forms S m := by
  induction h with
  | refl => exact hx
  | step h ih =>
    rw [forms]
    exact mem_image.mpr ⟨(0,x),mem_product.mpr ⟨mem_letters.mpr (.inl rfl),ih⟩,zero_add x⟩

theorem mem_forms : x ∈ forms S n ↔ Span S n x := by
  constructor
  · intro h
    induction n generalizing x with
    | zero => simp [forms] at h; subst x; exact .zero
    | succ n ih =>
      obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp h
      obtain ⟨ha,hb⟩ := mem_product.mp hp
      have h : Span S 1 a := by
        rcases mem_letters.mp ha with h|h|h
        · rw [show a = 0 from h]; exact .nil
        · exact .atom h
        · simpa using (Span.atom h).neg
      rw [add_comm n 1]
      exact h.add (ih hb)
  · intro h
    induction h with
    | zero => simp [forms]
    | @atom x hx =>
      exact mem_image.mpr ⟨(x,0),mem_product.mpr ⟨mem_letters.mpr (.inr (.inl hx)),
        by simp [forms]⟩,add_zero _⟩
    | add _ _ ih ig => exact forms_add ih ig
    | neg _ ih => exact forms_neg ih
    | mono _ h ih => exact forms_mono ih h

theorem forms_card (S : Finset H) (n : ℕ) : (forms S n).card ≤ (1+2*S.card)^n := by
  induction n with
  | zero => simp [forms]
  | succ n ih =>
    rw [forms,pow_succ']
    apply card_image_le.trans
    rw [card_product]
    refine Nat.mul_le_mul ?_ ih
    unfold letters
    have := card_insert_le 0 (S ∪ S.image Neg.neg)
    have := card_union_le S (S.image Neg.neg)
    have := card_image_le (f := Neg.neg) (s := S)
    omega

end Cyclic.Orders.Agreement
end
