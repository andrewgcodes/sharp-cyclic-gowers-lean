import OrdersGowersJoin

/-!
A one-step completion estimate for an arbitrary subfamily of completed
cubes. The loss is an explicit power depending only on the dimensions.
-/
noncomputable section
namespace Cyclic.Orders.Completion
open Finset Sharp
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k n : ℕ} {H V : Type} [AddCommGroup H] [AddCommGroup V]

open Cube (pr)
variable [Fintype H] {A : H → Prop} {q : H → V} {E : Params d H → Prop}

def exponent (k d : ℕ) := 2 * 4^(tags k d).card

lemma exponent_pos (k d : ℕ) : 1 ≤ exponent k d := by
  show 0 < exponent k d
  unfold exponent
  positivity

theorem match_power (hd : k ≤ d) (hE : ∀ x, E x → full k A q x) (T : Finset (Word d))
    (ht : T ⊆ tags k d) : (pr E)^(2 * 4^T.card) ≤ pr (matching E q T) := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [card_empty,pow_zero,mul_one]
    apply (collide (fun h x => E (h,x))).trans
    exact Cube.pr_mono fun z hz => ⟨hz.1,hz.2,fun s hs => (notMem_empty s hs).elim⟩
  | @insert s T hs ih =>
    have hsk := (mem_filter.mp (ht (mem_insert_self s T))).2
    obtain ⟨i,hi⟩ : ∃ i : Fin d, i ∉ s := by
      by_contra! he
      have hsum : d ≤ s.card := by
        simpa only [card_univ,Fintype.card_fin] using
          card_le_card (show (univ : Word d) ⊆ s from fun i _ => he i)
      omega
    rw [card_insert_of_notMem hs,pow_succ,← mul_assoc,pow_mul]
    have he := ih ((subset_insert s T).trans ht)
    exact (pow_le_pow_left₀ (pow_nonneg (Cube.pr_range _).1 _) he 4).trans
      (match_one hE hi hsk.ge T)

def extension (k : ℕ) (A : H → Prop) (q : H → V) (E : Params d H → Prop)
    (z : Params (d+1) H) : Prop :=
  full k A q z ∧ E (Fin.tail z.1,z.2) ∧ E (Fin.tail z.1,z.2+z.1 0)

theorem extend (hd : k ≤ d) (hE : ∀ x, E x → full k A q x) :
    (pr E)^(exponent k d) ≤ pr (extension k A q E) := by
  rw [← iso (glueEquiv d H) (extension k A q E)]
  apply (match_power hd hE _ (Subset.refl _)).trans
  apply Cube.pr_mono
  intro z hz
  refine ⟨glued_full hE hz,?_⟩
  simp only [glueEquiv,Equiv.coe_fn_mk,glued,Fin.tail_cons,Fin.cons_zero,add_sub_cancel]
  exact ⟨hz.1,hz.2.1⟩

theorem step (hd : k ≤ d) (A : H → Prop) (q : H → V) :
    (pr (full (d := d) k A q))^(exponent k d) ≤ pr (full (d := d+1) k A q) :=
  (extend hd (E := full (d := d) k A q) (fun _ h => h)).trans
    (Cube.pr_mono fun _ h => h.1)

#print axioms match_power
#print axioms extend
#print axioms step

end Cyclic.Orders.Completion
end
