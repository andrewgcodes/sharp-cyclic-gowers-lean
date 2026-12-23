import OrdersCoordCoset

/-! Submodularity of divergence lost under projection by additive
subgroups. In particular, the loss for translations by a generated
subgroup is at most the sum of losses for its generators. -/
noncomputable section
namespace Cyclic.Orders.Root
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {A : Type} [AddCommGroup A] [Fintype A]

omit [AddCommGroup A] in
lemma ent_redundant (ν : Law A) {B C : Type} [Fintype B] [Fintype C] {X : A → B}
    {Y : A → C} (h : determines X Y) :
    ν.ent (X ⊗ᵥ Y) = ν.ent X := by
  apply ν.ent_eq
  intro x y
  rw [pair_eq_iff]
  exact ⟨And.left,fun he => ⟨he,h x y he⟩⟩

lemma coset_submodular (ν : Law A) (K L : AddSubgroup A) :
    ν.ent (coset (K ⊔ L)) + ν.ent (coset (K ⊓ L)) ≤ ν.ent (coset K) + ν.ent (coset L) := by
  have h1 : determines (coset K) (coset (K ⊔ L)) := coset_mono le_sup_left
  have h2 : determines (coset L) (coset (K ⊔ L)) := coset_mono le_sup_right
  have h3 : determines (coset K ⊗ᵥ coset L) (coset (K ⊔ L)) :=
    fun x y he => h1 x y ((pair_eq_iff _ _ _ _).mp he).1
  have he : ν.ent (coset K ⊗ᵥ coset L) = ν.ent (coset (K ⊓ L)) :=
    ν.ent_eq fun _ _ => by rw [pair_eq_iff,coset_eq,coset_eq,coset_eq,AddSubgroup.mem_inf]
  have h := ν.cond_subadd (coset K) (coset L) (coset (K ⊔ L))
  simp only [Law.cond,ent_redundant ν h1,ent_redundant ν h2,ent_redundant ν h3,he] at h
  linarith

lemma log_card_submodular (K L : AddSubgroup A) :
    Real.log (Fintype.card ↥(K ⊔ L)) + Real.log (Fintype.card ↥(K ⊓ L)) ≤
      Real.log (Fintype.card K) + Real.log (Fintype.card L) := by
  rw [← Real.log_mul (by positivity) (by positivity),← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity) (by exact_mod_cast subgroup_card K L)

theorem loss_submodular (ν : Law A) (K L : AddSubgroup A) :
    loss ν (K ⊔ L) + loss ν (K ⊓ L) ≤ loss ν K + loss ν L := by
  simp only [loss_eq]
  linarith only [log_card_submodular K L,coset_submodular ν K L]

lemma loss_sup (ν : Law A) (K L : AddSubgroup A) :
    loss ν (K ⊔ L) ≤ loss ν K + loss ν L :=
  (le_add_of_nonneg_right (loss_nonneg ν (K ⊓ L))).trans (loss_submodular ν K L)

theorem loss_sup_finset (ν : Law A) {ι : Type} (s : Finset ι) (K : ι → AddSubgroup A) :
    loss ν (s.sup K) ≤ ∑ i ∈ s, loss ν (K i) := by
  induction s using Finset.induction_on with
  | empty => simp [loss_bot]
  | @insert i s hi ih =>
    rw [sup_insert,sum_insert hi]
    exact (loss_sup ν _ _).trans (add_le_add le_rfl ih)

#print axioms coset_submodular
#print axioms loss_submodular
#print axioms loss_sup_finset
end Cyclic.Orders.Root
