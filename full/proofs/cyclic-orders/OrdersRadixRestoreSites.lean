import OrdersRadixNarrowSupport

/-! Translate the table together with its true support.
Undoing the translation preserves the selected mass and
returns each retained pair to the given support. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
open Rebase (Low digit digit_cast digit_real shift)
open NearFour.Exact (center)
variable {p P : ℕ}
open Cube (pr)
open Sharp (eps)
open Rebase (time time_range)
open NearFour.Phase (bin bin_mem)
variable {n K m : ℕ}
open Return.Product (Freiman)


def restore (t : Low p) (R : Low p → Prop) (z : Low p) := R (z-t)

lemma restore_mass [NeZero p] (t : Low p) (R : Low p → Prop) :
    pr (restore t R) = pr R := by
  unfold restore
  simp only [sub_eq_add_neg]
  exact Cube.pr_equiv (Equiv.addRight (-t)) R

lemma shifted_lines {V : Type} [AddCommGroup V] {D : Low p → Prop}
    {f : Low p → V} (hf : Freiman (G:=fun _ : Fin 2 => ZMod p) D f) (t : Low p) :
    Freiman (G:=fun _ : Fin 2 => ZMod p) (portion D t) (fun z => f (z+t)) := by
  intro i a b c d ha hb hc hd ho hi
  apply hf i _ _ _ _ ha.1 hb.1 hc.1 hd.1
  · intro j hj
    obtain ⟨h₁,h₂,h₃⟩ := ho j hj
    simp only [Pi.add_apply,h₁,h₂,h₃,and_self]
  simp only [Pi.add_apply]
  rw [add_add_add_comm,hi,add_add_add_comm (c i)]

theorem restore_subset [NeZero p] [NeZero P] {E R : Low p → Prop} {t : Low p}
    {β : Low p → ZMod P} {W : Low p → ZMod P → ℂ} {A : Low p → ℂ}
    (h : Measured K n (portion E t) (fun z => β (z+t)) R W A) (z : Low p)
    (hz : restore t R z) : E z := by
  have he := ((h.2.2.2 (z-t) hz).1).1
  rwa [sub_add_cancel] at he

#print axioms restore_mass
#print axioms shifted_lines
#print axioms restore_subset

end Cyclic.Orders.Joint.Radix
end
