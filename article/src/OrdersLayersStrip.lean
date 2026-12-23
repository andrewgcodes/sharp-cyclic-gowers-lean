import OrdersNetworkIndex

/-! Strip upper faces in any order refining cardinality. An erased
vertex stays zero because all later faces point upward, giving one
factor for each Boolean vertex, independent of the model dimension. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open Finset Sampling
open scoped Classical
set_option autoImplicit false
variable {d a : ℕ} {H : Model d}

theorem Cube.initial_level {c : Vertex a → Vec d} (hc : H.Cube c)
    (s : Vertex a) (hz : ∀ t : Vertex a, t.card < s.card → c t = 0) :
    H.level s.card (c s) := by
  intro i hi
  have h (t : Vertex a) (ht : t.card < s.card) :
      Sampling.coeff t (fun w => c w i) = 0 := by
    induction t using Finset.strongInductionOn with
    | _ t ih =>
      rw [coeff_eq,hz t ht,Pi.zero_apply]
      rw [sum_eq_zero (fun u _ => ih _ (proper_lt u.property)
        ((card_lt_card (proper_lt u.property)).trans ht)),sub_zero]
  have he := expansion (hc.boolPoly i) s
  exact he.symm.trans (sum_eq_zero (fun t _ =>
    by simp [h t.val (t.property.trans_lt hi)]))

theorem Cube.bounded_faces (H : Model d) {a : ℕ} (P : (Vertex a → Vec d) → ℝ → Prop)
    (h0 : P (fun _ => 0) 0)
    (hm : ∀ c b u v, P c u → P b v → P (fun w => H.mul (c w) (b w)) (u+v))
    (hle : ∀ c u v, P c u → u ≤ v → P c v)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (h : ∀ (s : Vertex a) x, H.level s.card x → P (face s ∅ x) δ)
    (c : Vertex a → Vec d) (hc : H.Cube c) : P c ((2:ℝ)^a * δ) := by
  have aux (S : Finset (Vertex a))
      (hu : ∀ s ∈ S, ∀ t, s ⊆ t → t ∈ S)
      (f : Vertex a → Vec d) (hf : H.Cube f) (hz : ∀ t, t ∉ S → f t = 0) :
      P f (S.card * δ) := by
    induction S using Finset.strongInductionOn generalizing f with
    | _ S ih =>
      by_cases hS : S.Nonempty
      · obtain ⟨s,hs,hmin⟩ := S.exists_min_image Finset.card hS
        have hl := hf.initial_level s (fun t ht => hz t (fun hm => ht.not_ge (hmin t hm)))
        let b := face s ∅ (f s)
        have hb : H.Cube b := Cube.basic _ _ (by simp) (by simpa using hl)
        have hupper : ∀ u ∈ S.erase s, ∀ v, u ⊆ v → v ∈ S.erase s := by
          intro u hu' v huv
          obtain ⟨hne,huS⟩ := mem_erase.mp hu'
          refine mem_erase.mpr ⟨?_,hu u huS v huv⟩
          rintro rfl
          exact hne (eq_of_subset_of_card_le huv (hmin u huS))
        let g := fun w => H.mul (H.inv (b w)) (f w)
        have hg : ∀ t, t ∉ S.erase s → g t = 0 := by
          intro t ht
          by_cases he : t = s
          · subst t
            simp [g,b,face]
          have ht' : t ∉ S := fun hmem => ht (mem_erase.mpr ⟨he,hmem⟩)
          have hst : ¬s ⊆ t := fun hh => ht' (hu s hs t hh)
          simp [g,b,face,hst,hz t ht']
        have hh := ih (S.erase s) (erase_ssubset hs) hupper g (hb.inv.mul hf) hg
        have hp := hm b g _ _ (h s (f s) hl) hh
        have hcard : S.card = (S.erase s).card+1 := (card_erase_add_one hs).symm
        simp only [g,H.mul_inv_cancel] at hp
        rw [hcard,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
        exact hp
      have he : f = fun _ => 0 := funext fun t => hz t (fun ht => hS ⟨_,ht⟩)
      rw [he]
      exact hle _ _ _ h0 (mul_nonneg (Nat.cast_nonneg _) hδ)
  have hh := aux univ (fun _ _ _ _ => mem_univ _) c hc
    (fun t ht => (ht (mem_univ _)).elim)
  simpa [Vertex] using hh

#print axioms Cube.initial_level
#print axioms Cube.bounded_faces
end Cyclic.Orders.Nil.Model
end
