import OrdersHistoricalRate

/-! Concatenating private lists and padding to a fixed rank
preserves each coefficient bound without a rounding loss. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open Denom.Exact (IBox)
open Cyclic.Orders.Joint.Dilation (Seed mult Covers)
variable {V : Type} [AddCommGroup V] {d l n m : ℕ}

def Includes (P : Fin l → V) (Q : Fin d → V) :=
  ∀ {n : ℕ} {x : V}, IBox n Q x → IBox n P x

theorem Includes.trans {P : Fin l → V} {Q : Fin d → V} {R : Fin m → V}
    (h₁ : Includes P Q) (h₂ : Includes Q R) : Includes P R := fun h => h₁ (h₂ h)

lemma includes_left (P : Fin l → V) (Q : Fin d → V) : Includes (Fin.append P Q) P := by
  intro k x hx
  simpa only [add_zero] using hx.append (IBox.zero Q k)

lemma includes_right (P : Fin l → V) (Q : Fin d → V) : Includes (Fin.append P Q) Q :=
  fun h => IBox.right P h

theorem pad (P : Fin l → V) (hl : l ≤ m) :
    ∃ Q : Fin m → V, Includes Q P := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hl
  exact ⟨_,includes_left P (0 : Fin j → V)⟩

theorem pack_three (P : Fin l → V) (Q : Fin d → V) (R : Fin m → V)
    (h : l+d+m ≤ n) :
    ∃ U : Fin n → V, Includes U P ∧ Includes U Q ∧ Includes U R := by
  obtain ⟨U,hU⟩ := pad (Fin.append (Fin.append P Q) R) h
  have h₁ : Includes U (Fin.append P Q) := hU.trans (includes_left (Fin.append P Q) R)
  exact ⟨U,h₁.trans (includes_left _ _),h₁.trans (includes_right _ _),
    hU.trans (includes_right _ _)⟩

#print axioms pack_three
end Cyclic.Orders.Joint.Menu
end
