import OrdersCoordVariableDefs

/-! Reindexing vertex families along arbitrary maps of Boolean cubes.
Contributions with coincident arguments are summed before comparison. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Variable
open Finset
open scoped Classical
set_option autoImplicit false
variable {k m j L : ℕ} {H V : Type} [AddCommGroup H] [AddCommGroup V]

def push (s : Word k → Word m) (A : Word k → V) (v : Word m) : V :=
  ∑ w, if s w = v then A w else 0

theorem push_np {A : Word k → H → ℝ} (s : Word k → Word m)
    (h : ∀ w, NP j L (A w)) (v : Word m) :
    NP j (2^k*L) (push s A v) := by
  have hn (w : Word k) : NP j L (if s w = v then A w else 0) := by
    split
    · apply h
    exact NP.const H j L 0
  simpa only [Word,Fintype.card_finset,Fintype.card_fin] using! NP.sum_fun hn

omit [AddCommGroup H] in
lemma push_sum (s : Word k → Word m) (A : Word k → H → ℝ) (x : Word m → H) :
    ∑ v, push s A v (x v) = ∑ w, A w (x (s w)) := by
  simp only [push,Finset.sum_apply,ite_apply,Pi.zero_apply]
  rw [sum_comm]
  simp

lemma push_eval (s : Word k → Word m) (A : Word k → H → ℝ) (c : Params m H) :
    eval (push s A) c = ∑ w, A w (slot (s w) c) := push_sum s A _

lemma push_select (s : Word k → Word m) (A : Word k → V) (P : Word m → Prop)
    [DecidablePred P] :
    (∑ v, if P v then push s A v else 0) = ∑ w, if P (s w) then A w else 0 := by
  rw [← sum_filter]
  unfold push
  rw [sum_comm]
  simp

lemma push_row (s : Word k → Word m) (A : Word k → V) (u : Word m) :
    row (push s A) u = ∑ w, if u ⊆ s w then A w else 0 :=
  push_select s A (fun v => u ⊆ v)

lemma row_sub (A B : Word k → V) (u : Word k) : row (A-B) u = row A u - row B u := by
  simp only [row,Pi.sub_apply,← sum_sub_distrib]
  exact sum_congr rfl (fun w _ => by split <;> simp)

lemma eval_sub (A B : Word k → H → ℝ) (c : Params k H) :
    eval (A-B) c = eval A c - eval B c := by
  simp only [eval,Pi.sub_apply,sum_sub_distrib]

def liftSet (w : Word k) : Word (k+1) := w.map (Fin.succEmb k)

lemma lift_slot (w : Word k) (c : Params k H) (b : H) :
    slot (liftSet w) (Fin.cons b c.1,c.2) = slot w c :=
  Gowers.vertex_cons _ _ _ _

lemma add_slot (w : Word k) (c : Params k H) (b : H) :
    slot (insert 0 (liftSet w)) (Fin.cons b c.1,c.2) = slot w (c.1,c.2+b) :=
  Gowers.vertex_cons_insert _ _ _ _

@[simp] lemma lift_mem (w : Word k) (i : Fin k) : i.succ ∈ liftSet w ↔ i ∈ w := by
  exact mem_map' (Fin.succEmb k)

@[simp] lemma lift_zero (w : Word k) : 0 ∉ liftSet w := Gowers.zero_notMem_succ _

lemma lift_card (w : Word k) : (liftSet w).card = w.card := card_map _

lemma lift_subset (u : Word k) (v : Word (k+1)) :
    liftSet u ⊆ v ↔ ∀ i ∈ u, Fin.succ i ∈ v := by
  constructor
  · exact fun h i hi => h ((lift_mem _ _).mpr hi)
  intro h i hi
  obtain ⟨l,hl,rfl⟩ := mem_map.mp hi
  exact h _ hl

/-- A shorter support can be padded with repetitions of the base axis. -/
lemma select_axes (u : Word k) (hu : u.card ≤ j) :
    ∃ τ : Fin j → Fin (k+1), ∀ w : Word k, (∀ i, τ i ∈ insert 0 (liftSet w)) ↔ u ⊆ w := by
  let e : ↥u ≃ Fin u.card := Fintype.equivFinOfCardEq (Fintype.card_coe u)
  let τ := fun i : Fin j => if h : i.val < u.card then
    (e.symm ⟨i.val,h⟩).val.succ else 0
  refine ⟨τ,fun w => ⟨?_,?_⟩⟩
  · intro h l hl
    let t := e ⟨l,hl⟩
    have hh := h ⟨t.val,t.isLt.trans_le hu⟩
    have ht : τ ⟨t.val,t.isLt.trans_le hu⟩ = l.succ := by
      rw [show τ ⟨t.val,t.isLt.trans_le hu⟩ = (e.symm t).val.succ from dif_pos t.isLt]
      simp [t]
    simpa only [ht,mem_insert,Fin.succ_ne_zero,false_or,lift_mem] using hh
  intro hw i
  unfold τ
  split
  · exact mem_insert_of_mem ((lift_mem _ _).mpr (hw (Subtype.property _)))
  exact mem_insert_self _ _

#print axioms push_select
#print axioms select_axes
end Cyclic.Orders.Agreement.Variable
