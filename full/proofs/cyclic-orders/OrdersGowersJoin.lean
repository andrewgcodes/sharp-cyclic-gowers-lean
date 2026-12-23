import OrdersGowersMatch

/-! Join two parallel cubes at a fresh coordinate. Agreement on the
origin faces of size k−1 suffices by Boolean inversion. -/
noncomputable section
namespace Cyclic.Orders.Completion
open Finset Sharp
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k n : ℕ} {H V : Type} [AddCommGroup H] [AddCommGroup V]


def raised (s : Word d) : Word (d+1) := s.map (Fin.succEmb d)

lemma raised_powerset (s : Word d) :
    (raised s).powerset = s.powerset.map (mapEmbedding (Fin.succEmb d)).toEmbedding := by
  symm
  apply eq_of_subset_of_card_le
  · intro w hw
    obtain ⟨t,ht,rfl⟩ := mem_map.mp hw
    exact mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp ht))
  · simp [raised]

lemma word_split (w : Word (d+1)) : ∃ s : Word d, w = raised s ∨ w = insert 0 (raised s) := by
  have he : (univ : Word (d+1)) = insert 0 (univ.map (Fin.succEmb d)) := by
    rw [Fin.univ_succ,cons_eq_insert]
    rfl
  have hw : w.erase 0 ∈ (univ.map (Fin.succEmb d)).powerset :=
    mem_powerset.mpr (subset_insert_iff.mp (by rw [← he]; exact subset_univ _))
  rw [Gowers.succ_powerset] at hw
  obtain ⟨s,_,hs⟩ := mem_map.mp hw
  change raised s = w.erase 0 at hs
  refine ⟨s,?_⟩
  rw [hs]
  by_cases hm : 0 ∈ w
  · exact Or.inr (insert_erase hm).symm
  · exact Or.inl (erase_eq_of_notMem hm).symm

lemma raised_face (q : H → V) (s : Word d) (h : Fin d → H) (t x : H) :
    face q (raised s) (Fin.cons t h) x = face q s h x := by
  unfold face variation
  rw [raised_powerset,sum_map]
  refine sum_congr rfl fun w _ => ?_
  change ((-1:ℤ)^(w.map (Fin.succEmb d)).card) •
    q (Gowers.vertex (Fin.cons t h) x (w.map (Fin.succEmb d))) = _
  rw [card_map,Gowers.vertex_cons]

def tags (k d : ℕ) : Finset (Word d) := univ.filter (fun s => s.card+1=k)

def glued (z : Pairs d H) : Params (d+1) H :=
  (Fin.cons (z.2.2-z.2.1) z.1,z.2.1)

def glueEquiv (d : ℕ) (H : Type) [AddCommGroup H] : Pairs d H ≃ Params (d+1) H where
  toFun := glued
  invFun z := (Fin.tail z.1,z.2,z.2+z.1 0)
  left_inv := by
    rintro ⟨h,x,y⟩
    simp only [glued,Fin.tail_cons,Fin.cons_zero,add_sub_cancel]
  right_inv := by
    rintro ⟨h,x⟩
    simp only [glued,add_sub_cancel_left,Fin.cons_self_tail]

lemma glued_full {E : Params d H → Prop} {q : H → V} {A : H → Prop}
    (hE : ∀ x, E x → full k A q x) {z : Pairs d H}
    (hz : matching E q (tags k d) z) : full k A q (glued z) := by
  rcases z with ⟨h,x,y⟩
  have hx := hE _ hz.1
  have hy := hE _ hz.2.1
  constructor
  · intro w
    obtain ⟨s,rfl|rfl⟩ := word_split w
    · simp only [slot,glued,raised,Gowers.vertex_cons]
      exact hx.1 s
    · simp only [slot,glued,raised,Gowers.vertex_cons_insert,add_sub_cancel]
      exact hy.1 s
  · apply low_iff.mpr
    intro w hw
    change face q w (Fin.cons (y-x) h) x = 0
    obtain ⟨s,rfl|rfl⟩ := word_split w
    · rw [raised_face]
      exact low_iff.mp hx.2 s (by simpa only [raised,card_map] using hw)
    have hi : (0 : Fin (d+1)) ∉ raised s := Gowers.zero_notMem_succ s
    rw [face_insert _ hi,Fin.cons_zero,add_sub_cancel,raised_face,raised_face,sub_eq_zero]
    rw [card_insert_of_notMem hi,raised,card_map] at hw
    by_cases hs : k ≤ s.card
    · exact (low_iff.mp hx.2 s hs).trans (low_iff.mp hy.2 s hs).symm
    exact hz.2.2 s (mem_filter.mpr ⟨mem_univ s,by omega⟩)

#print axioms glued_full

end Cyclic.Orders.Completion
end
