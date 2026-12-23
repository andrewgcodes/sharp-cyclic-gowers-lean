import OrdersDefs

/-! Boolean inversion with a positive sign at the base. Applying the
alternating subset transform twice recovers the original function. -/
noncomputable section
namespace Cyclic.Orders.Completion
open Finset Sharp
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k n : ℕ} {H V : Type} [AddCommGroup H] [AddCommGroup V]

def variation (f : Word d → V) (s : Word d) :=
  ∑ t ∈ s.powerset, ((-1 : ℤ)^t.card) • f t

theorem variation_univ (f : Word d → V) : variation f univ = alt f := by
  rw [variation,powerset_univ,alt]

theorem variation_congr {f g : Word d → V} {s : Word d} (h : ∀ t ⊆ s, f t = g t) :
    variation f s = variation g s :=
  sum_congr rfl fun t ht => congrArg _ (h t (mem_powerset.mp ht))

theorem variation_insert (f : Word d → V) {s : Word d} {i : Fin d} (hi : i ∉ s) :
    variation f (insert i s) = variation f s - variation (fun t => f (insert i t)) s := by
  rw [variation,sum_powerset_insert hi,variation,variation,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro t ht
  have hn : i ∉ t := fun hm => hi (mem_powerset.mp ht hm)
  rw [card_insert_of_notMem hn,pow_succ,mul_neg_one,neg_smul]

theorem variation_sub (f g : Word d → V) (s : Word d) :
    variation (fun t => f t - g t) s = variation f s - variation g s := by
  simp only [variation,smul_sub,sum_sub_distrib]

theorem inversion (s : Word d) (f : Word d → V) : variation (variation f) s = f s := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [variation]
  | @insert i s hi ih =>
    let g := fun t => f (insert i t)
    have h : variation (fun t => variation f (insert i t)) s =
        variation (fun t => variation f t - variation g t) s :=
      variation_congr fun t ht => variation_insert f (fun hm => hi (ht hm))
    rw [variation_insert _ hi,h,variation_sub,ih,ih,sub_sub_cancel]

def signed (f : Word d → V) (s : Word d) := ((-1 : ℤ)^s.card) • f s

lemma sign_sum (f : Word d → V) (s : Word d) :
    variation (signed f) s = ∑ t ∈ s.powerset, f t := by
  refine sum_congr rfl fun t _ => ?_
  rw [signed,smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul]

theorem low_iff {f : Word d → V} : low k f ↔ ∀ s, k ≤ s.card → variation f s = 0 := by
  constructor
  · rintro ⟨c,hc,he⟩ s hs
    have h : f = variation (signed c) := funext fun t => (he t).trans (sign_sum c t).symm
    rw [h,inversion,signed,hc _ hs,smul_zero]
  · intro h
    refine ⟨signed (variation f),fun s hs => ?_,fun s => ?_⟩
    · rw [signed,h _ hs,smul_zero]
    · exact (inversion s f).symm

theorem low_self {f : Word d → V} : low d f ↔ alt f = 0 := by
  rw [low_iff,← variation_univ]
  refine ⟨fun h => h _ (by simp),?_⟩
  intro h s hs
  have he := eq_of_subset_of_card_le (subset_univ s) (by simpa)
  exact he.symm ▸ h

theorem full_self (A : H → Prop) (q : H → V) (x : Params d H) :
    full d A q x ↔ exactCube A q x := by rw [full,exactCube,low_self]

#print axioms inversion
#print axioms low_iff
#print axioms full_self

end Cyclic.Orders.Completion
end
