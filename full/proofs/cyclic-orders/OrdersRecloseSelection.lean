import OrdersRecloseDrop

/-! Test each small image only after imposing all
earlier exact kernels. This costs the dimension of the
frequency vectors times the number of tests per small image. -/
noncomputable section
namespace Cyclic.Orders.Joint.Reclose
open Finset Module
open NearFour (Vec)
open Coord (integral)
open NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

open scoped Matrix
open Denom.Exact (ev)
open NearFour.Exact.KernelGrid (cast cast_integral cast_surj)
variable {d n p : ℕ} {I : Type} {a : I → Fin d → ℤ}
variable {X Y H : Type} [Fact (Nat.Prime p)] [AddCommGroup Y]
    [Module (ZMod p) Y] [FiniteDimensional (ZMod p) Y]
    {b M : ℕ} (f : X → Y) (L : I → Y →ₗ[ZMod p] ZMod p) (pass : H → X → Prop)


theorem select_tests (D : Set X)
    (detect : ∀ U : Set X, U ⊆ D → ∀ i, (spectrum f L U i).card ≤ M →
      ∃ S : Finset H, S.card ≤ b ∧ ∀ x ∈ U, (∀ h ∈ S, pass h x) → L i (f x) = 0) :
    ∃ U : Set X, ∃ S : Finset H, U ⊆ D ∧ S.card ≤ finrank (ZMod p) Y * b ∧
      (∀ x ∈ D, (∀ h ∈ S, pass h x) → x ∈ U) ∧ settled f L M U := by
  suffices aux : ∀ n : ℕ, ∀ V : Set X, V ⊆ D →
      finrank (ZMod p) (testSpace (p:=p) f V) ≤ n →
      ∃ U : Set X, ∃ S : Finset H, U ⊆ V ∧ S.card ≤ n*b ∧
        (∀ x ∈ V, (∀ h ∈ S, pass h x) → x ∈ U) ∧ settled f L M U from
    aux _ D (Set.Subset.refl _) (Submodule.finrank_le _)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V hV hn
    by_cases done : settled f L M V
    · exact ⟨V,∅,Set.Subset.refl _,by simp,fun _ hx _ => hx,done⟩
    unfold settled at done
    push Not at done
    obtain ⟨i,hi,x,hx,hne⟩ := done
    obtain ⟨S,hs,hS⟩ := detect V hV i hi
    let V' := testKernel f L V i
    let k := finrank (ZMod p) (testSpace (p:=p) f V')
    have hk : k < n := (kernel_drop f L hx hne).trans_le hn
    obtain ⟨U,T,hU,ht,hT,hu⟩ := ih k hk V' (fun _ h => hV h.1) le_rfl
    refine ⟨U,T∪S,fun _ h => (hU h).1,?_,?_,hu⟩
    · refine (card_union_le ..).trans ((Nat.add_le_add ht hs).trans ?_)
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hk
    intro y hy hp
    exact hT y ⟨hy,hS y hy (fun h hh => hp h (mem_union_right _ hh))⟩
      (fun h hh => hp h (mem_union_left _ hh))

#print axioms select_tests

end Cyclic.Orders.Joint.Reclose
end
