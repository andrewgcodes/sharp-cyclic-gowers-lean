import OrdersChartLater
import OrdersChartTransport

/-! A common stable subset of the first coordinates, including
coordinates taken from different rows of the input relation. -/
noncomputable section
namespace Cyclic.Orders.Joint.Chart
open Finset NearFour
open NearFour.ShortGrid (col stride radius stride_pos stride_upper combine Coeff graph)
open Sharp (eps)
open Rectify (Within inner)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r n K C B : ℕ} {b : Fin r → Vec r}
open Cube (pr)
variable {I : Type} [Fintype I] [Nonempty I] [NeZero p]
    {Z : ZMod p → Vec r}

def marked (Z : ZMod p → Vec r) (n : ℕ) (P : ZMod p → Prop) :=
  ∀ x, P x → ∀ y, P y → ∀ v, Realizes Z (x-y) v → ‖v‖ ≤ eps n → Z x-Z y = v

theorem stable_part (hz : Lifts n Z) (hs : StableGrid n Z) (D : ZMod p × I → Prop) :
    ∃ P : ZMod p → Prop, marked Z n P ∧
    pr D * eps n * eps n ≤ pr (fun z => D z ∧ P z.1) := by
  obtain ⟨E,hE,he⟩ := hs
  obtain ⟨a,ha⟩ := Catalogue.gain D (fun z t => z.1+t ∈ E)
    (fun z _ => hE.trans_eq (Cube.pr_equiv (Equiv.addLeft z.1) (· ∈ E)).symm)
  obtain ⟨u,hu⟩ := common_value (fun z : ZMod p × I => defect Z (z.1,a))
    (Cube.values (defect Z)) hz.regular (fun z => Cube.value_mem _ (z.1,a))
    (fun z => D z ∧ z.1+a ∈ E)
  refine ⟨fun x => x+a ∈ E ∧ defect Z (x,a) = u,?_,
    ((mul_le_mul_of_nonneg_right ha (eps_pos _).le).trans hu).trans
      (Cube.pr_mono fun _ hz => ⟨hz.1.1,hz.1.2,hz.2⟩)⟩
  rintro x ⟨hx,h₁⟩ y ⟨hy,h₂⟩ v hv hn
  have h := he _ hx _ hy v (by rwa [add_sub_add_right_eq_sub]) hn
  have e := h₁.trans h₂.symm
  simp only [defect] at e
  have eq : Z x-Z y = Z (x+a)-Z (y+a) := by
    rw [← sub_eq_zero] at e
    apply sub_eq_zero.mp
    convert e using 1
    abel
  exact eq.trans h

#print axioms stable_part
end Cyclic.Orders.Joint.Chart
end
