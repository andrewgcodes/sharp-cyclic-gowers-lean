import OrdersMomentsCommonDefs
import OrdersShortAgreementClose

/-! A single dictionary handles all differences, all subsums and all
bounded changes of arguments. The dictionary does not depend on a cube. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube Nil
open scoped Classical BigOperators
set_option autoImplicit false

open Propagate
namespace Reduce
variable {k e b L M : ℕ} {H : Type} [AddCommGroup H] {F D : Finset (H → ℝ)}

def Controls (e L M : ℕ) (F D : Finset (H → ℝ)) :=
  ∀ f ∈ F, ∀ c : Params (e+1) H, ∀ S : Finset H,
    (∀ w, Span S (2^L) (slot w c)) →
      N (e-1) M D S (alt (fun w => f (slot w c)))

theorem hierarchy (e : ℕ) (he : 1 ≤ e) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {H : Type} [AddCommGroup H] {F : Finset (H → ℝ)} {L : ℕ}, 2 ≤ L →
      Dict e L F → ∃ D, Dict (e-1) (L^C) D ∧ Controls e L (L^C) F D := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  obtain ⟨a,ha,hl⟩ := lower e
  obtain ⟨b,hb,hcl⟩ := close e
  obtain ⟨C,hC,hr⟩ := (((Rate.self.pow a).pow b).add
    ((Rate.self.pow a).add (cost_rate e ((Rate.self.pow a).pow b) Rate.self)))
  refine ⟨C,hC,?_⟩
  intro H _ F L hL hF
  obtain ⟨E,hE,hstep⟩ := hl hL hF
  obtain ⟨D,hD,hd,ht⟩ := hcl (hL.trans (le_pow ha)) hE
  have hsize := hr L hL
  dsimp only at hsize
  refine ⟨D,hd.mono (by omega),?_⟩
  intro f hf c S hs
  have hstep' : Chain e (L^a) F D := fun g hg q => (hstep g hg q).enlarge
    (image_mono _ (product_subset_product hD (Subset.refl _)))
  have hx := hstep'.reduce (n := L) (m := cost e ((L^a)^b) L) (S := S)
    (fun g hg x hx => ht.value S L g hg x hx) hf c hs
  exact hx.mono (by omega)

lemma mem_points_base (c : Params k H) : c.2 ∈ points c := by
  simp [points,inputs,args]

lemma mem_points_step (c : Params k H) (i : Fin k) : c.1 i ∈ points c := by
  unfold points inputs
  exact mem_union_right _ (mem_biUnion.mpr
    ⟨i,mem_univ _,mem_image_of_mem _ (mem_singleton_self _)⟩)

lemma points_card (c : Params k H) : (points c).card ≤ 1+k := by
  unfold points inputs
  apply (card_union_le _ _).trans
  apply Nat.add_le_add
  · simp [args]
  · exact card_biUnion_le.trans (by simp [args])

lemma span_slot (c : Params k H) (w : Word k) : Span (points c) (1+k) (slot w c) := by
  simpa only [mul_one] using slot_span (.atom (mem_points_base c))
    (fun i => .atom (mem_points_step c i)) w

lemma Controls.on_points (hc : Controls e L M F D) (hL : e+2 ≤ L)
    {f} (hf : f ∈ F) (c : Params (e+1) H) :
    N (e-1) M D (points c) (alt (fun t => f (slot t c))) :=
  hc _ hf c _ (fun w => (span_slot c w).mono (le_trans (by omega) (le_two L)))

end Reduce
#print axioms Reduce.hierarchy
end Cyclic.Orders.Agreement
end
