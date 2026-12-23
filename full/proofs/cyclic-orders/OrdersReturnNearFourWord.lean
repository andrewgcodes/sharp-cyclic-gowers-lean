import OrdersNearFourDefs

/-! Formal words of differences, retaining endpoints even at identical
horizontal increments. Length always counts coefficients in absolute value. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Sharp
open Cube (pr pr_mono)
open scoped Classical BigOperators
set_option autoImplicit false

abbrev Formal (H : Type) := H × H → ℤ

namespace Formal
variable {H I J V W α : Type} [AddCommGroup V] [AddCommGroup W]

def Valid (w : Formal H) (tag : H → I) := ∀ x y, w (x,y) ≠ 0 → tag x = tag y

def edge (x y : H) : Formal H := Pi.single (x,y) 1

variable {u v : Formal H} {tag : H → I}

lemma valid_zero (tag : H → I) : Valid 0 tag := fun _ _ h => (h rfl).elim

lemma valid_edge {x y : H} (h : tag x = tag y) : Valid (edge x y) tag := by
  intro a b hw
  by_cases he : (a,b) = (x,y)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact h
  · exact (hw (Pi.single_eq_of_ne he 1)).elim

lemma Valid.mono (h : Valid u tag) {g : H → J}
    (he : ∀ x y, tag x = tag y → g x = g y) : Valid u g :=
  fun x y hw => he x y (h x y hw)

lemma Valid.add (hu : Valid u tag) (hv : Valid v tag) : Valid (u+v) tag := by
  intro x y hw
  by_cases h : u (x,y) = 0
  · exact hv x y (by simpa only [Pi.add_apply,h,zero_add] using hw)
  exact hu _ _ h

lemma Valid.neg (hu : Valid u tag) : Valid (-u) tag :=
  fun x y hw => hu x y (fun h => hw (by rw [Pi.neg_apply,h,neg_zero]))

lemma Valid.sub (hu : Valid u tag) (hv : Valid v tag) : Valid (u-v) tag := by
  rw [sub_eq_add_neg]
  exact hu.add hv.neg

lemma Valid.zsmul (hu : Valid u tag) (c : ℤ) : Valid (c • u) tag :=
  fun x y hw => hu x y (fun h => hw (by rw [Pi.smul_apply,h,smul_zero]))

lemma Valid.nsmul (hu : Valid u tag) (c : ℕ) : Valid (c • u) tag := by
  rw [← natCast_zsmul]
  exact hu.zsmul _

lemma Valid.sum {s : Finset α} {w : α → Formal H} (h : ∀ i ∈ s, Valid (w i) tag) :
    Valid (∑ i ∈ s, w i) tag := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact valid_zero _
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h _ (mem_insert_self _ _)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

variable [Fintype H]

def length (w : Formal H) := ∑ z, (w z).natAbs

def eval (w : Formal H) (f : H → V) := ∑ z, w z • (f z.1 - f z.2)

@[simp] lemma length_zero : length (0 : Formal H) = 0 := by simp [length]
@[simp] lemma length_edge (x y : H) : length (edge x y) = 1 := by
  simp [length,edge,Pi.single_apply,apply_ite Int.natAbs]

lemma length_add (u v : Formal H) : length (u+v) ≤ length u + length v := by
  rw [length,length,length,← sum_add_distrib]
  exact sum_le_sum fun _ _ => Int.natAbs_add_le _ _

@[simp] lemma length_neg (u : Formal H) : length (-u) = length u := by simp [length]

lemma length_sub (u v : Formal H) : length (u-v) ≤ length u + length v := by
  rw [sub_eq_add_neg]
  exact (length_add _ _).trans_eq (by rw [length_neg])

@[simp] lemma length_zsmul (c : ℤ) (w : Formal H) : length (c • w) = c.natAbs * length w := by
  simp only [length,Pi.smul_apply,zsmul_eq_mul,Int.cast_id,Int.natAbs_mul,mul_sum]

@[simp] lemma length_nsmul (c : ℕ) (w : Formal H) : length (c • w) = c * length w := by
  rw [← natCast_zsmul,length_zsmul,Int.natAbs_natCast]

lemma length_sum (s : Finset α) (w : α → Formal H) :
    length (∑ i ∈ s, w i) ≤ ∑ i ∈ s, length (w i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (length_add _ _).trans (Nat.add_le_add_left ih _)

@[simp] lemma eval_zero (f : H → V) : eval 0 f = 0 := by simp [eval]
@[simp] lemma eval_edge (x y : H) (f : H → V) : eval (edge x y) f = f x - f y := by
  simp [eval,edge,Pi.single_apply,ite_smul]

lemma eval_add (u v : Formal H) (f : H → V) : eval (u+v) f = eval u f + eval v f := by
  simp only [eval,Pi.add_apply,add_smul,sum_add_distrib]

lemma eval_sub (u v : Formal H) (f : H → V) : eval (u-v) f = eval u f - eval v f := by
  simp only [eval,Pi.sub_apply,sub_smul,sum_sub_distrib]

lemma eval_neg (u : Formal H) (f : H → V) : eval (-u) f = -eval u f := by
  simp only [eval,Pi.neg_apply,neg_smul,sum_neg_distrib]

lemma eval_zsmul (c : ℤ) (w : Formal H) (f : H → V) : eval (c • w) f = c • eval w f := by
  simp only [eval,Pi.smul_apply,zsmul_eq_mul,Int.cast_id,mul_smul,smul_sum]

lemma eval_nsmul (c : ℕ) (w : Formal H) (f : H → V) : eval (c • w) f = c • eval w f := by
  rw [← natCast_zsmul,eval_zsmul,natCast_zsmul]

lemma eval_sum (s : Finset α) (w : α → Formal H) (f : H → V) :
    eval (∑ i ∈ s, w i) f = ∑ i ∈ s, eval (w i) f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,eval_add,ih]

lemma eval_add_fun (u : Formal H) (f g : H → V) : eval u (f+g) = eval u f + eval u g := by
  simp only [eval,Pi.add_apply,add_sub_add_comm,smul_add,sum_add_distrib]

lemma eval_sub_fun (u : Formal H) (f g : H → V) : eval u (f-g) = eval u f - eval u g := by
  simp only [eval,Pi.sub_apply,sub_sub_sub_comm,smul_sub,sum_sub_distrib]

lemma eval_map (u : Formal H) (L : V →+ W) (f : H → V) :
    eval u (fun x => L (f x)) = L (eval u f) := by simp only [eval,map_sum,map_zsmul,map_sub]

lemma eval_apply (u : Formal H) (f : H → I → V) (i : I) :
    eval u f i = eval u (fun x => f x i) := by
  simp only [eval,Finset.sum_apply,Pi.smul_apply,Pi.sub_apply]

lemma Valid.eval_eq_zero (hu : Valid u tag) (f : H → V)
    (he : ∀ x y, tag x = tag y → f x = f y) : eval u f = 0 := by
  apply sum_eq_zero
  rintro ⟨x,y⟩ _
  by_cases h : u (x,y) = 0
  · simp [h]
  · simp [he x y (hu x y h)]

end Formal
end Cyclic.Orders.NearFour
end
