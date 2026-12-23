import OrdersGateRechart

/-! For real measurements the difference from the column
model vanishes exactly on the shorter relations. The model
can have unbounded readout coefficients. -/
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

open Test (Tests Sparse horizon)
variable {I W : Type} [Fintype I] [Fintype W] [Nonempty W]
  {m q J s n : ℕ} {A : I → Z m} {z : W → I} {o : I}
  {F : I → ℝ} {B₀ : Fin d → ℝ} {D : ℕ}

def dot (B : Fin d → ℝ) : Vec d →ₗ[ℝ] ℝ := Fintype.linearCombination ℝ B

lemma dot_real (B : Fin d → ℝ) (x : Z d) : dot B (realZ x) = read B x := by
  rw [dot,Fintype.linearCombination_apply,read_apply]
  exact sum_congr rfl fun i _ => Int.cast_smul_eq_zsmul ℝ _ _

def residual (F : I → ℝ) (D : ℕ) (B : Fin d → ℝ) (v : I → Vec d) (i : I) :=
  D • F i - dot B (v i)

theorem exact_residual {v : I → Vec d} {L : Fin d → Z m →+ ℝ}
    (h : Realized A (fun i => D • F i) B₀ v L n a) (w) (hw : Tests A n w) :
    eval (residual F D B₀ v) w = 0 := by
  obtain ⟨y,he,hy⟩ := h.2.2 w hw
  change eval (fun i => D • F i - (dot B₀).toAddMonoidHom (v i)) w = 0
  rw [Menu.eval_sub,Menu.eval_map,← hy,← he]
  exact sub_eq_zero.mpr (dot_real B₀ y).symm

#print axioms exact_residual
end Cyclic.Orders.Joint.Gate
end
