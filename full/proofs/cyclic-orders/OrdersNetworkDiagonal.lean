import OrdersNetworkDiagonalExpand

/-! A choice of one summand in each of m positions omits at least one
of m+1 increments. With m increments the only surviving choices are
permutations, giving the signed factorial on the leading term. -/

noncomputable section
namespace Cyclic.Orders.Agreement.Coarse
open Finset Moments
open scoped Classical BigOperators
set_option autoImplicit false
variable {H V : Type} [AddCommGroup H] [AddCommGroup V] {m k : ℕ}

namespace Diagonal

def steps (k : ℕ) : Finset (Option (Fin k)) := univ.image some

@[simp] lemma steps_card (k : ℕ) : (steps k).card = k := by
  rw [steps,card_image_of_injective _ (Option.some_injective _),card_univ,Fintype.card_fin]

lemma unused (F : (Fin m → H) → V) (c : Params k H) (r : Fin m → Option (Fin k))
    (h : ¬steps k ⊆ univ.image r) :
    signed univ (fun w => F (pick c w ∘ r)) = 0 := by
  obtain ⟨u,hu,hn⟩ := not_subset.mp h
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  apply signed_unused i
  intro w
  apply congrArg F
  funext j
  have hr : r j ≠ some i := fun hj => hn (mem_image.mpr ⟨j,mem_univ _,hj⟩)
  simp only [Function.comp_apply]
  cases he : r j with
  | none => rfl
  | some l =>
    have hl : l ≠ i := fun e => hr (he.trans (congrArg some e))
    simp [pick,hl]

lemma high (F : (Fin m → H) → V) (c : Params (m+1) H) :
    (∑ r : Fin m → Option (Fin (m+1)), signed univ (fun w => F (pick c w ∘ r))) = 0 := by
  refine sum_eq_zero fun r _ => unused F c r ?_
  intro h
  have he := (card_le_card h).trans card_image_le
  rw [steps_card,card_univ,Fintype.card_fin] at he
  omega

def noBase (r : Fin m → Fin k) : Fin m → Option (Fin k) := some ∘ r

lemma noBase_injective : Function.Injective (noBase (m:=m) (k:=k)) := by
  intro x y h
  exact funext fun i => Option.some.inj (congrFun h i)

lemma covered {r : Fin m → Option (Fin m)} (hr : steps m ⊆ univ.image r) :
    r ∈ univ.image (noBase (m:=m) (k:=m)) := by
  have hh : steps m = univ.image r := eq_of_subset_of_card_le hr
    (card_image_le.trans (by rw [steps_card,card_univ,Fintype.card_fin]))
  have h (i) : ∃ j, some j = r i := by
    have hm : r i ∈ steps m := hh.symm ▸ mem_image_of_mem r (mem_univ i)
    obtain ⟨j,_,hj⟩ := mem_image.mp hm
    exact ⟨j,hj⟩
  choose f hf using h
  exact mem_image.mpr ⟨f,mem_univ _,funext hf⟩

lemma main (F : (Fin m → H) → V) (hz : vanishes F) (hs : Moments.symm F)
    (c : Params m H) :
    (∑ r : Fin m → Option (Fin m), signed univ (fun w => F (pick c w ∘ r))) =
      m.factorial • (((-1:ℤ)^m) • F c.1) := by
  let o : Fin m → Unit := fun _ => ()
  let u := (univ : Finset (Fin m → Fin m)).image noBase
  rw [← sum_subset (subset_univ u) (fun r _ hr => unused F c r (fun h => hr (covered h)))]
  unfold u
  rw [sum_image (Set.injOn_of_injective noBase_injective)]
  have ht (r : Fin m → Fin m) (w) : pick c w ∘ noBase r = term o o c.1 r w := by
    funext i; simp [noBase,term,pick,o]
  simp_rw [ht,term_sum_raw F hs hz o o c.1]
  rw [← sum_filter,sum_const]
  simpa [o,Moments.multiplicity,Moments.Fibre,Fintype.card_subtype] using
    congrArg (fun n : ℕ => n • (((-1:ℤ)^m) • F c.1)) (matching_count o)

end Diagonal

theorem diagonal_high (m : ℕ) : ∃ C : ℕ, ∀ {H V : Type} [AddCommGroup H] [AddCommGroup V]
    (Q : Moments.Budget V) (F : (Fin m → H) → V),
    (∀ i x a b, Q.holds 1 (Cube.defect (line F i x) a b)) →
    ∀ c : Params (m+1) H, Q.holds C (alt (fun w => F (fun _ => slot w c))) := by
  refine ⟨2^(m+1)*Diagonal.cost (m+1+1) m,?_⟩
  intro H V _ _ Q F hf c
  have h := Diagonal.alternating Q F hf c
  rw [Diagonal.high,sub_zero] at h
  exact h

theorem diagonal_main (m : ℕ) : ∃ C : ℕ, ∀ {H V : Type} [AddCommGroup H] [AddCommGroup V]
    (Q : Moments.Budget V) (F : (Fin m → H) → V),
    (∀ i x a b, Q.holds 1 (Cube.defect (line F i x) a b)) →
    Moments.vanishes F → Moments.symm F → ∀ c : Params m H,
    Q.holds C (alt (fun w => F (fun _ => slot w c)) - m.factorial • (((-1:ℤ)^m) • F c.1)) := by
  refine ⟨2^m*Diagonal.cost (m+1) m,?_⟩
  intro H V _ _ Q F hf hz hs c
  have h := Diagonal.alternating Q F hf c
  rw [Diagonal.main F hz hs] at h
  exact h

#print axioms diagonal_high
#print axioms diagonal_main

end Cyclic.Orders.Agreement.Coarse
end
