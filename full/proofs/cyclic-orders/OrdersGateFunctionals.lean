import OrdersGateFrame

/-! Extend the real component and each circle coordinate
separately. No relation is divided inside the target. -/
noncomputable section
namespace Cyclic.Orders.Joint.Gate
open Finset Module
open Sharp (Z eps)
open Menu (eval cost)
open NearFour (Vec)
open NearFour.Anchor (realZ realZ_bound box mem_box read read_apply)
open NearFour.Metric (quotient quot_int extend_of_kernel)
open scoped Classical BigOperators
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] {d r k a : ℕ} {B : Fin d → G}

namespace Frame
variable (P : Frame B r a)

def transverse : Z d →+ Vec d :=
  AddMonoidHom.mk' (fun x => realZ x - ∑ i, P.c (realZ x) i • realZ (P.v i)) (by
    intro x y
    simp only [map_add,Pi.add_apply,add_smul,sum_add_distrib]
    abel)

def coord (i : Fin r) : Z d →+ ℝ :=
  AddMonoidHom.mk' (fun x => P.c (realZ x) i)
    (fun x y => by simp only [map_add,Pi.add_apply])

theorem project :
    ∃ L : G →+ Vec d, ∀ x, L (read B x) = P.transverse x := by
  let _ : DivisibleBy (Vec d) ℤ := by
    apply divisibleByOfSMulRightSurj
    intro n hn y
    refine ⟨(n:ℝ)⁻¹ • y,?_⟩
    change n • ((n:ℝ)⁻¹ • y) = y
    rw [← Int.cast_smul_eq_zsmul ℝ,smul_inv_smul₀ (by exact_mod_cast hn)]
  apply extend_of_kernel (read B).toAddMonoidHom P.transverse
  intro x hx
  exact sub_eq_zero.mpr (P.recover x hx)

theorem character (i : Fin r) :
    ∃ L : G →+ UnitAddCircle, ∀ x, L (read B x) = quotient (P.c (realZ x) i) := by
  apply extend_of_kernel (read B).toAddMonoidHom (quotient.comp (P.coord i))
  intro x hx
  obtain ⟨b,hb⟩ := P.integral x hx i
  change quotient (P.c (realZ x) i) = 0
  rw [hb,quot_int]

#print axioms project
#print axioms character
end Frame
end Cyclic.Orders.Joint.Gate
end
