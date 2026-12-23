import OrdersGowersBoolean

/-! Restriction along a chord. Each surviving monomial either misses a free
bit or uses only free positions, where the two ends coincide. -/

noncomputable section
namespace Cyclic.Orders.Chord
open Finset Completion
open scoped Classical BigOperators symmDiff
set_option autoImplicit false

variable {d k : ℕ} {H V : Type} [AddCommGroup H] [AddCommGroup V]
variable {w v : Word d} {e : Fin k ↪ Fin d}

def Common (e : Fin k ↪ Fin d) (w v : Word d) : Prop :=
  ∀ i, e i ∈ w ↔ e i ∈ v

def face (e : Fin k ↪ Fin d) (w : Word d) (t : Word k) : Word d :=
  w ∆ t.map e

theorem choose_common (hd : 6*(k+1)+10 ≤ d+1) (ha : apart w v) :
    ∃ e : Fin k ↪ Fin d, Common e w v := by
  let s : Word d := (w ∆ v)ᶜ
  have hs : k ≤ Fintype.card s := by
    rw [Fintype.card_coe, show s = (w ∆ v)ᶜ by rfl, card_compl, Fintype.card_fin,
      Finset.symmDiff_def]
    have hh := ha.2
    omega
  let j := (Fin.castLEEmb hs).trans (Fintype.equivFin s).symm.toEmbedding
  refine ⟨j.trans (Function.Embedding.subtype _), ?_⟩
  intro i
  change (j i).val ∈ w ↔ (j i).val ∈ v
  have hm := (j i).property
  simp only [s, mem_compl, Finset.symmDiff_def, mem_union, mem_sdiff] at hm
  tauto

theorem unused (f : Word k → V) (i : Fin k)
    (hi : ∀ t, f (insert i t) = f t) : alt f = 0 := by
  rw [← variation_univ, ← insert_erase (mem_univ i), variation_insert _ (notMem_erase _ _)]
  simp only [hi, sub_self]

theorem face_insert (w s : Word d) (t : Word k) {i : Fin k} (hi : e i ∉ s) :
    s ⊆ face e w (insert i t) ↔ s ⊆ face e w t := by
  have h : ∀ j ∈ s, j ∈ face e w (insert i t) ↔ j ∈ face e w t := by
    intro j hj
    have hne : j ≠ e i := by rintro rfl; exact hi hj
    simp [face, Finset.symmDiff_def, map_insert, hne]
  exact ⟨fun hs j hj => (h j hj).mp (hs hj), fun hs j hj => (h j hj).mpr (hs hj)⟩

theorem same_on_common (h : Common e w v) (t : Word k) :
    univ.map e ⊆ face e w t ↔ univ.map e ⊆ face e v t := by
  have hf : ∀ j ∈ univ.map e, j ∈ face e w t ↔ j ∈ face e v t := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := mem_map.mp hj
    simp only [face, Finset.symmDiff_def, mem_union, mem_sdiff, h i]
  exact ⟨fun hs j hj => (hf j hj).mp (hs hj), fun hs j hj => (hf j hj).mpr (hs hj)⟩

theorem term (h : Common e w v) (s : Word d) (hs : s.card ≤ k) (a : V) :
    alt (fun t => (if s ⊆ face e v t then a else 0) -
        (if s ⊆ face e w t then a else 0)) = 0 := by
  by_cases hh : ∀ i, e i ∈ s
  · have hu : univ.map e ⊆ s := by
      intro j hj
      obtain ⟨i, _, rfl⟩ := mem_map.mp hj
      exact hh i
    have he : univ.map e = s := eq_of_subset_of_card_le hu (by simpa)
    simp [← he, alt, same_on_common h]
  · obtain ⟨i, hi⟩ := not_forall.mp hh
    apply unused _ i
    intro t
    simp only [face_insert v s t hi, face_insert w s t hi]

theorem alt_chord (h : Common e w v) {f : Word d → V} (hf : low (k+1) f) :
    alt (fun t => f (face e v t) - f (face e w t)) = 0 := by
  obtain ⟨c, hc, he⟩ := hf
  have hsum (u : Word d) : f u = ∑ s : Word d, if s ⊆ u then c s else 0 := by
    rw [he, ← sum_filter]
    congr 1
    ext; simp
  simp only [alt, hsum, ← sum_sub_distrib, Finset.smul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun s _ => ?_
  rcases le_or_gt s.card k with hs | hs
  · exact term h s hs (c s)
  · simp [hc _ hs]

def step (w : Word d) (j : Fin d) (a : H) := if j ∈ w then -a else a

def extract (e : Fin k ↪ Fin d) (w : Word d) (x : Params d H) : Params k H :=
  (fun i => step w (e i) (x.1 (e i)), slot w x)

theorem sum_all (s : Word d) (f : Fin d → H) :
    ∑ i ∈ s, f i = ∑ i, if i ∈ s then f i else 0 := by
  rw [← sum_filter]
  simp

theorem point (e : Fin k ↪ Fin d) (w : Word d) (x : Params d H) (t : Word k) :
    slot (face e w t) x = slot t (extract e w x) := by
  change x.2 + (∑ i ∈ w ∆ t.map e, x.1 i) = (x.2 + ∑ i ∈ w, x.1 i) +
    ∑ i ∈ t, step w (e i) (x.1 (e i))
  rw [add_assoc, ← sum_map (f := fun i => step w i (x.1 i)), sum_all, sum_all w,
    sum_all (t.map e), ← sum_add_distrib]
  refine congrArg (x.2 + ·) (sum_congr rfl fun i _ => ?_)
  by_cases hw : i ∈ w <;> by_cases ht : i ∈ t.map e <;>
    simp [Finset.symmDiff_def, step, hw, ht]

theorem point_shift (h : Common e w v) (x : Params d H) (t : Word k) :
    slot (face e v t) x = slot t (extract e w x) + (slot v x - slot w x) := by
  rw [point]
  have hs (i : Fin k) : step v (e i) (x.1 (e i)) = step w (e i) (x.1 (e i)) := by
    simp only [step, h i]
  change slot v x + ∑ i ∈ t, step v (e i) (x.1 (e i)) =
    (slot w x + ∑ i ∈ t, step w (e i) (x.1 (e i))) + (slot v x - slot w x)
  simp only [hs]
  abel

theorem exact_derivative (h : Common e w v) {x : Params d H} {A : H → Prop} {q : H → V}
    (hx : full (k+1) A q x) :
    exactCube (fun y => A y ∧ A (y + (slot v x - slot w x)))
      (fun y => q (y + (slot v x - slot w x)) - q y) (extract e w x) := by
  constructor
  · intro t
    exact ⟨point e w x t ▸ hx.1 (face e w t), point_shift h x t ▸ hx.1 (face e v t)⟩
  · have hh := alt_chord h hx.2
    simp only [point_shift h, point e w] at hh
    exact hh

#print axioms exact_derivative
end Cyclic.Orders.Chord
end
