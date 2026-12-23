import OrdersCoordVariableIndex

/-! On a split, axis zero contains the second part of the increment.
The old axes are shifted up by one. The two ways to select a split
axis recover the two distinct support equations. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Variable
open Finset
open Moments (grow tail slot_eq sum_pin sum_update slot_insert)
open scoped Classical
set_option autoImplicit false
variable {k j : ℕ} {H V : Type} [AddCommGroup H] [AddCommGroup V]

def growKey (i : Fin k) (w : Word k) : Word (k+1) :=
  if i ∈ w then insert 0 (liftSet w) else liftSet w

def tailKey (i : Fin k) (w : Word k) : Word (k+1) :=
  insert i.succ (growKey i w)

def second (i : Fin k) (u : Word k) : Word (k+1) :=
  insert 0 (liftSet (u.erase i))

def joint (i : Fin k) (A P Q : Word k → V) : Word (k+1) → V :=
  push (growKey i) A - push liftSet P - push (tailKey i) Q

lemma grow_slot (i : Fin k) (w : Word k) (c : Params k H) (b : H) :
    slot (growKey i w) (Fin.cons b c.1,c.2) = slot w (grow i c b) := by
  by_cases hi : i ∈ w
  · rw [growKey,if_pos hi,add_slot]
    simp only [grow,slot_eq,Pi.add_apply,sum_add_distrib,sum_pin,if_pos hi]
    abel
  rw [growKey,if_neg hi,lift_slot]
  simp only [grow,slot_eq,Pi.add_apply,sum_add_distrib,sum_pin,if_neg hi,add_zero]

lemma grow_succ (i l : Fin k) (w : Word k) : l.succ ∈ growKey i w ↔ l ∈ w := by
  by_cases h : i ∈ w <;> simp [growKey,h]

lemma grow_zero (i : Fin k) (w : Word k) : 0 ∈ growKey i w ↔ i ∈ w := by
  by_cases h : i ∈ w <;> simp [growKey,h]

lemma tail_slot (i : Fin k) (w : Word k) (c : Params k H) (b : H) :
    slot (tailKey i w) (Fin.cons b c.1,c.2) = slot w (tail i c b) := by
  by_cases hi : i ∈ w
  · rw [tailKey,insert_eq_of_mem ((grow_succ _ _ _).mpr hi),grow_slot]
    simp only [grow,tail,slot_eq,Pi.add_apply,sum_add_distrib,sum_pin,sum_update,if_pos hi]
    abel
  rw [tailKey,slot_insert (mt (grow_succ _ _ _).mp hi),grow_slot]
  simp only [grow,tail,slot_eq,Pi.add_apply,sum_add_distrib,sum_pin,sum_update,if_neg hi,
    Fin.cons_succ]
  abel

lemma joint_eval (i : Fin k) (A P Q : Word k → H → ℝ) (c : Params k H) (b : H) :
    eval (joint i A P Q) (Fin.cons b c.1,c.2) =
      eval A (grow i c b) - eval P c - eval Q (tail i c b) := by
  rw [joint,eval_sub,eval_sub,push_eval,push_eval,push_eval]
  simp only [grow_slot,tail_slot,lift_slot,eval]

lemma parent_support (i : Fin k) (u w : Word k) :
    liftSet u ⊆ growKey i w ↔ u ⊆ w := by
  rw [lift_subset]
  simp only [grow_succ]
  exact ⟨fun h _ hi => h _ hi,fun h _ hi => h hi⟩

lemma tail_support (i : Fin k) (u w : Word k) :
    liftSet u ⊆ tailKey i w ↔ u.erase i ⊆ w := by
  simp only [lift_subset,tailKey,mem_insert,Fin.succ_inj,grow_succ]
  constructor
  · intro h l hl
    obtain ⟨hne,hu⟩ := mem_erase.mp hl
    exact (h _ hu).resolve_left hne
  intro h l hl
  by_cases he : l = i
  · exact .inl he
  exact .inr (h (mem_erase.mpr ⟨he,hl⟩))

lemma second_grow {i : Fin k} {u : Word k} (hu : i ∈ u) (w : Word k) :
    second i u ⊆ growKey i w ↔ u ⊆ w := by
  rw [second,insert_subset_iff,grow_zero,parent_support,← insert_subset_iff,insert_erase hu]

lemma second_tail {i : Fin k} {u : Word k} (hu : i ∈ u) (w : Word k) :
    second i u ⊆ tailKey i w ↔ u ⊆ w := by
  have h0 : 0 ∈ tailKey i w ↔ i ∈ w := by simp [tailKey,grow_zero,Ne.symm (Fin.succ_ne_zero i)]
  rw [second,insert_subset_iff,h0,tail_support,erase_idem,← insert_subset_iff,insert_erase hu]

lemma first_row (i : Fin k) (A P Q : Word k → V) (u : Word k) :
    row (joint i A P Q) (liftSet u) = row A u - row P u - row Q (u.erase i) := by
  rw [joint,row_sub,row_sub,push_row,push_row,push_row]
  simp only [parent_support,tail_support]
  simp only [liftSet,map_subset_map,row]

lemma second_row (i : Fin k) (A P Q : Word k → V) {u : Word k} (hu : i ∈ u) :
    row (joint i A P Q) (second i u) = row A u - row Q u := by
  have hn (w : Word k) : ¬ second i u ⊆ liftSet w :=
    fun h => lift_zero w (h (mem_insert_self _ _))
  rw [joint,row_sub,row_sub,push_row,push_row,push_row]
  simp only [second_grow hu,second_tail hu,hn,if_false,sum_const_zero,sub_zero,row]

theorem joint_split (B : Balls V) (D : ℕ) (i : Fin k) (A P Q : Word k → V)
    (h : ∀ v : Word (k+1), v.card ≤ j → B.near D (row (joint i A P Q) v))
    (u : Word k) (hu : u.card ≤ j) : Split B D i A P Q u := by
  have hf := h (liftSet u) ((lift_card u).trans_le hu)
  rw [first_row] at hf
  unfold Split
  split
  · rename_i hi
    have he : (second i u).card ≤ j := by
      rw [second,card_insert_of_notMem (lift_zero _),lift_card,card_erase_add_one hi]
      exact hu
    exact ⟨by rw [← second_row i A P Q hi]; exact h _ he,hf⟩
  rename_i hi
  rwa [erase_eq_of_notMem hi] at hf

#print axioms joint_eval
#print axioms joint_split
end Cyclic.Orders.Agreement.Variable
