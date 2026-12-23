import OrdersQuotDefs

/-! Opposite faces in arbitrary dimension, indexed by deleting a
specified bit. The remaining coordinates retain their relative order. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open MeasureTheory Finset Filter
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {a d : ℕ} (G : Model d)


variable (i : Fin (a+1))

def lower (w : Vertex a) : Vertex (a+1) := w.map i.succAboveEmb
def upper (w : Vertex a) : Vertex (a+1) := insert i (lower i w)
def eraseAt (w : Vertex (a+1)) : Vertex a :=
  w.preimage i.succAboveEmb i.succAboveEmb.injective.injOn

def side₀ {Y : Type} (x : Vertex (a+1) → Y) : Vertex a → Y := x ∘ lower i
def side₁ {Y : Type} (x : Vertex (a+1) → Y) : Vertex a → Y := x ∘ upper i

@[simp] lemma lower_card (w : Vertex a) : (lower i w).card = w.card := card_map _
@[simp] lemma lower_omit (w : Vertex a) : i ∉ lower i w := by
  intro hi
  obtain ⟨j,_,he⟩ := mem_map.mp hi
  exact Fin.succAbove_ne i j he

@[simp] lemma upper_card (w : Vertex a) : (upper i w).card = w.card+1 := by
  rw [upper,card_insert_of_notMem (lower_omit i _),lower_card]

@[simp] lemma upper_mem (w : Vertex a) : i ∈ upper i w := mem_insert_self _ _

@[simp] lemma lower_eraseAt (w : Vertex (a+1)) : lower i (eraseAt i w) = w.erase i := by
  ext j
  constructor
  · intro hj
    obtain ⟨t,ht,rfl⟩ := mem_map.mp hj
    exact mem_erase.mpr ⟨Fin.succAbove_ne _ _,mem_preimage.mp ht⟩
  · intro hj
    obtain ⟨hne,hm⟩ := mem_erase.mp hj
    obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq hne
    exact mem_map.mpr ⟨t,mem_preimage.mpr hm,rfl⟩

@[simp] lemma eraseAt_lower (w : Vertex a) : eraseAt i (lower i w) = w :=
  preimage_map _ _

@[simp] lemma eraseAt_upper (w : Vertex a) : eraseAt i (upper i w) = w := by
  apply (mapEmbedding i.succAboveEmb).injective
  change lower i _ = lower i _
  rw [lower_eraseAt,upper,erase_insert (lower_omit i _)]

lemma face_cases (w : Vertex (a+1)) : ∃ v, w = lower i v ∨ w = upper i v := by
  refine ⟨eraseAt i w,?_⟩
  rw [upper,lower_eraseAt]
  by_cases hm : i ∈ w
  · exact Or.inr (insert_erase hm).symm
  · exact Or.inl (erase_eq_of_notMem hm).symm

lemma face_index :
    (univ.erase i).powerset = univ.map (mapEmbedding i.succAboveEmb).toEmbedding := by
  symm
  apply eq_of_subset_of_card_le
  · intro w hw
    obtain ⟨u,_,rfl⟩ := mem_map.mp hw
    apply mem_powerset.mpr
    intro j hj
    exact mem_erase.mpr ⟨fun e => lower_omit i u (e ▸ hj),mem_univ _⟩
  · rw [card_map,card_univ,Fintype.card_finset,Fintype.card_fin,card_powerset,
      card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,Nat.add_sub_cancel]

lemma lower_mono (s t : Vertex a) : mono (lower i s) (lower i t) = mono s t := by
  simp only [mono,lower,map_subset_map]

lemma lower_upper_mono (s t : Vertex a) : mono (lower i s) (upper i t) = mono s t := by
  rw [mono,upper,if_congr (subset_insert_iff_of_notMem (lower_omit i s)) rfl rfl]
  exact lower_mono i s t

lemma upper_lower_mono (s t : Vertex a) : mono (upper i s) (lower i t) = 0 := by
  rw [mono,if_neg (fun h => lower_omit i t (h (upper_mem i s)))]

lemma upper_mono (s t : Vertex a) : mono (upper i s) (upper i t) = mono s t := by
  have he : upper i s ⊆ upper i t ↔ lower i s ⊆ upper i t :=
    insert_subset_iff.trans (and_iff_right (upper_mem i t))
  simpa only [mono,he] using lower_upper_mono i s t

lemma eraseAt_mono (s : Vertex a) (t : Vertex (a+1)) :
    mono s (eraseAt i t) = mono (lower i s) t := by
  obtain ⟨t,rfl|rfl⟩ := face_cases i t
  · rw [eraseAt_lower,lower_mono]
  · rw [eraseAt_upper,lower_upper_mono]

lemma side₀_continuous {Y : Type} [TopologicalSpace Y] :
    Continuous (side₀ (Y := Y) i) := continuous_pi fun _ => continuous_apply _

lemma side₁_continuous {Y : Type} [TopologicalSpace Y] :
    Continuous (side₁ (Y := Y) i) := continuous_pi fun _ => continuous_apply _

#print axioms face_cases
#print axioms face_index

end Cyclic.Orders.Nil.Model
end
