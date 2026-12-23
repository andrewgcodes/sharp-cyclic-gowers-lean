import OrdersGowersBoolean

/-! An origin face depends only on the steps along that face. Splitting
off a new direction compares its two parallel copies. -/
noncomputable section
namespace Cyclic.Orders.Completion
open Finset Sharp
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k n : ℕ} {H V : Type} [AddCommGroup H] [AddCommGroup V]


def face (q : H → V) (s : Word d) (h : Fin d → H) (x : H) : V :=
  variation (fun w => q (Gowers.vertex h x w)) s

lemma vertex_congr {h h' : Fin d → H} (x : H) {s : Word d}
    (hs : ∀ j ∈ s, h j = h' j) :
    Gowers.vertex h x s = Gowers.vertex h' x s := by
  unfold Gowers.vertex
  rw [sum_congr rfl hs]

lemma face_congr (q : H → V) {s : Word d} {h h' : Fin d → H}
    (hs : ∀ j ∈ s, h j = h' j) (x : H) : face q s h x = face q s h' x := by
  refine variation_congr fun t ht => congrArg q (vertex_congr x ?_)
  exact fun j hj => hs j (ht hj)

lemma face_single (q : H → V) {s : Word d} {i : Fin d} (hi : i ∉ s)
    (h : Fin d → H) (v x : H) :
    face q s (h+Pi.single i v) x = face q s h x := by
  apply face_congr
  intro j hj
  rw [Pi.add_apply, Pi.single_eq_of_ne (show j ≠ i from fun he => hi (he ▸ hj)),add_zero]

lemma face_insert (q : H → V) {s : Word d} {i : Fin d} (hi : i ∉ s)
    (h : Fin d → H) (x : H) :
    face q (insert i s) h x = face q s h x - face q s h (x+h i) := by
  unfold face
  rw [variation_insert _ hi]
  congr 1
  exact variation_congr fun t ht => congrArg q (Gowers.vertex_insert _ _ (fun hm => hi (ht hm)))

lemma face_univ (q : H → V) (h : Fin d → H) (x : H) :
    face q univ h x = alt (fun w => q (slot w (h,x))) := variation_univ _

lemma face_zero_iff (q : H → V) (i : Fin d) (h : Fin d → H) (x : H) :
    face q univ h x = 0 ↔
    face q (univ.erase i) h x = face q (univ.erase i) h (x+h i) := by
  have he := face_insert q (notMem_erase i univ) h x
  rw [insert_erase (mem_univ i)] at he
  rw [he,sub_eq_zero]

lemma parallel {q : H → V} {A : H → Prop} {s : Word d} {i : Fin d}
    (hi : i ∉ s) (hs : k ≤ s.card + 1)
    {h : Fin d → H} {x : H} (hc : full k A q (h,x)) :
    face q s h x = face q s h (x+h i) := by
  have he : face q (insert i s) h x = 0 :=
    low_iff.mp hc.2 _ (by rw [card_insert_of_notMem hi]; exact hs)
  rwa [face_insert _ hi,sub_eq_zero] at he

#print axioms parallel

end Cyclic.Orders.Completion
end
