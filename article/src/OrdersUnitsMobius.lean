import OrdersVariableDefs
import OrdersMomentsWeights

/-! Boolean inversion of every variable vertex row. We use positive
base sign both for the outer transform and for the differences.
The two transforms cancel exactly over every additive group. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset
open Moments (sign diff face signed)
open scoped Classical
set_option autoImplicit false
variable {k : ℕ} {H V : Type} [AddCommGroup H] [AddCommGroup V]

theorem signed_involution (s : Word k) (F : Word k → V) :
    signed s (fun u => signed u F) = F s := by
  induction s using Finset.induction_on generalizing F with
  | empty => simp [Moments.signed]
  | @insert i s hi ih =>
    have he : signed s (fun u => signed (insert i u) F) =
        signed s (fun u => signed u F - signed u (fun w => F (insert i w))) := by
      refine Moments.signed_congr fun u hu => ?_
      exact Moments.signed_insert (fun h => hi (hu h)) _
    rw [Moments.signed_insert hi,he,Moments.signed_sub,sub_sub_cancel]
    exact ih _

theorem diff_moment (A : Params k H → Word k → H → V) (c : Params k H) (u : Word k) :
    diff u (moment A u c) c =
      ∑ w : Word k, if u ⊆ w then diff u (A c w) c else 0 := by
  simp only [Moments.diff,Moments.signed,moment,Finset.sum_apply,smul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  by_cases h : u ⊆ w
  · simp only [if_pos h]
  simp [h]

theorem expansion (A : Params k H → Word k → H → V) (c : Params k H) :
    (∑ w, A c w (slot w c)) = ∑ u, sign u • diff u (moment A u c) c := by
  simp only [diff_moment,smul_sum,smul_ite,smul_zero]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [← sum_filter,show univ.filter (fun u => u ⊆ w) = w.powerset by ext; simp]
  exact (signed_involution w (fun t => A c w (slot t c))).symm

theorem expansion_row (A : Word k → H → V) (c : Params k H) :
    (∑ w, A w (slot w c)) = ∑ u, sign u • diff u (∑ w, if u ⊆ w then A w else 0) c :=
  expansion (fun _ => A) c

theorem moment_diagonal (T : H → H → V) (u : Word k) (c : Params k H) :
    moment (fun y w => sign w • T (slot w y)) u c = face u T c := by
  rw [← Moments.moment_face,Moments.moment,sum_filter]
  rfl

theorem expansion_diag (T : H → H → V) (c : Params k H) :
    alt (fun w => T (slot w c) (slot w c)) = ∑ u, sign u • diff u (face u T c) c := by
  have h := expansion (fun y w => sign w • T (slot w y)) c
  simp only [moment_diagonal,Pi.smul_apply] at h
  exact h

theorem expansion_sub (A : Params k H → Word k → H → V) (T : H → H → V) (c : Params k H) :
    (∑ w, A c w (slot w c)) - alt (fun w => T (slot w c) (slot w c)) =
      ∑ u, sign u • diff u (moment A u c - face u T c) c := by
  rw [expansion A c,expansion_diag T c,← sum_sub_distrib]
  simp only [Moments.diff_sub,smul_sub]

#print axioms expansion
#print axioms expansion_diag
#print axioms expansion_sub
end Cyclic.Orders.Agreement
end
