import OrdersShearCombinedLaw

/-! An interleaved coordinate belongs to exactly one
factor, retaining its weight. Count a cumulative layer by
forgetting the sorting and keeping its factor index. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)
open Gowers
variable {s : ℕ} {B : ℝ} {a b : ℂ} {X Y : Vec r} {U V : Vec s}


theorem interleaved_layers {I : Type} [Fintype I] {d : I → ℕ}
    (G : ∀ j, Nil.Model (d j)) (i : ℕ) :
    Fintype.card (Layer (Nil.Interleaved.model G).w i) ≤
      ∑ j, Fintype.card (Layer (G j).w i) := by
  let f : Layer (Nil.Interleaved.model G).w i → Σ j, Layer (G j).w i :=
    fun a => ⟨(Nil.Interleaved.order G a.val).1,⟨(Nil.Interleaved.order G a.val).2,a.property⟩⟩
  let forget : (Σ j, Layer (G j).w i) → Nil.Interleaved.Idx d := fun a => ⟨a.1,a.2.val⟩
  have hi : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    apply (Nil.Interleaved.order G).injective
    exact congrArg forget he
  simpa only [Fintype.card_sigma] using Fintype.card_le_of_injective f hi

theorem combined_card (r s i : ℕ) :
    Fintype.card (Layer (combined r s).w i) ≤
      Fintype.card (Layer (grade 3 r) i) + Fintype.card (Layer (grade 2 s) i) := by
  have h := interleaved_layers (factors r s) i
  rw [Fintype.sum_bool,add_comm] at h
  exact h

def jointBudget (A : ℕ) := layerConstant 3 A + layerConstant 2 A

theorem combined_profile (hn : 1 ≤ n) (hr : r ≤ A*n) (hs : s ≤ A*n^2) :
    profile (combined r s).w 3 (jointBudget A) n :=
  fun i hi hi' => (combined_card r s i).trans (joint_card hn hr hs hi hi')

theorem total_bound (hn : 1 ≤ n) (hr : r ≤ A*n) (hs : s ≤ A*n^2) :
    total r s ≤ jointBudget A*n^2 := by
  have hh := combined_profile hn hr hs
  have he : profile (combined r s).w (combined r s).step (jointBudget A) n := by
    rw [combined_step]
    exact hh
  have hd := ArrayLift.profile.size (G:=combined r s) he (by rw [combined_step]; decide)
  rw [combined_step] at hd
  exact hd

#print axioms interleaved_layers
#print axioms combined_card
#print axioms combined_profile
#print axioms total_bound

end Cyclic.Orders.Joint.Shear
end
