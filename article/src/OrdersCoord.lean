import OrdersCoordEntropy
import OrdersCoordSpan

/-! Entropy tensorization on signed lines. We use one spanning
family for the full group and two disjoint three-line families for
each triple. This avoids division by two in the underlying group. -/
noncomputable section
namespace Cyclic.Orders.Root
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} {H : Type} [AddCommGroup H]

lemma T_eq {a b c : Index d} {x y : Params d H} :
    T a b c x = T a b c y ↔
      ∀ i, i ≠ a → i ≠ b → i ≠ c → z x i = z y i := by
  unfold T
  rw [coset_eq]
  change (∀ i, i ≠ a → i ≠ b → i ≠ c → z (x-y) i = 0) ↔ _
  simp only [z_sub,sub_eq_zero]

variable [Fintype H] (ν : Law (Params d H))

lemma e_eq (a b : Index d) (s : Bool) : e ν a b s = loss ν (line a b s) := rfl

lemma e_nonneg (a b : Index d) (s : Bool) : 0 ≤ e ν a b s :=
  loss_nonneg ν (line a b s)

private lemma three_bound (B K L M : AddSubgroup (Params d H)) (h : B ≤ K ⊔ L ⊔ M) :
    loss ν B ≤ loss ν K + loss ν L + loss ν M :=
  (loss_mono ν h).trans ((loss_sup ν _ _).trans (add_le_add (loss_sup ν _ _) le_rfl))

theorem triple_bound (a b c : Index d) (_hab : a ≠ b) (_hac : a ≠ c) (_hbc : b ≠ c) :
    2 * (ν.KL (Law.unif _) - divAt ν (Law.unif _) (T a b c)) ≤
      e ν a b true + e ν a b false + e ν a c true +
      e ν a c false + e ν b c true + e ν b c false := by
  have h1 := three_bound ν _ _ _ _ (block_first a b c)
  have h2 := three_bound ν _ _ _ _ (block_second a b c)
  change 2 * loss ν (block a b c) ≤ _
  simp only [e_eq]
  linarith only [h1,h2]

theorem global_bound (hd : 2 ≤ d+1) :
    ν.KL (Law.unif _) ≤
      ∑ a : Index d, ∑ b ∈ univ.erase a, ∑ s : Bool, e ν a b s := by
  let Y (a b : Index d) : AddSubgroup (Params d H) := univ.sup (line a b)
  let Z (a : Index d) : AddSubgroup (Params d H) := (univ.erase a).sup (Y a)
  have h : (⊤ : AddSubgroup (Params d H)) ≤ univ.sup Z := by
    apply all_span hd
    intro a b hb s
    exact Finset.le_sup_of_le (f := Z) (mem_univ a)
      (Finset.le_sup_of_le (f := Y a) (mem_erase.mpr ⟨hb,mem_univ b⟩)
        (Finset.le_sup (f := line (H := H) a b) (mem_univ s)))
  rw [← loss_top]
  apply (loss_mono ν h).trans
  apply (loss_sup_finset ν univ Z).trans
  apply sum_le_sum
  intro a _
  apply (loss_sup_finset ν (univ.erase a) (Y a)).trans
  exact sum_le_sum fun b _ => loss_sup_finset ν univ (line a b)

#print axioms slot_factor
#print axioms triple_factor
#print axioms T_eq
#print axioms global_bound
#print axioms triple_bound
end Cyclic.Orders.Root
