import OrdersRecloseDetect

/-! Use scalar detection inside each conditional
image. Only the selected scalars are retained, and the
final conclusion is simultaneous over every index. -/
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
open Sharp (eps)


def passes (n : ℕ) (h : I × ZMod p) (x : X) :=
  |center (h.2 * L h.1 (f x))| ≤ eps (n+3)

set_option maxHeartbeats 1800000 in
theorem joint_detection (hb : 1 ≤ b) (hp : 2^(n+3) ≤ p) (D : Set X) :
    ∃ U : Set X, ∃ S : Finset (I × ZMod p), U ⊆ D ∧
      S.card ≤ finrank (ZMod p) Y * b ∧
      (∀ x ∈ D, (∀ h ∈ S, passes f L n h x) → x ∈ U) ∧
      settled f L (2^(n*b)) U := by
  refine select_tests (b:=b) (M:=2^(n*b)) f L (passes f L n) D ?_
  intro U _ i hi
  obtain ⟨c,hc⟩ := arc_detection hb hp _ hi
  let h : Fin b → I × ZMod p := fun j => (i,c j)
  refine ⟨univ.image h,card_image_le.trans (by simp),?_⟩
  intro x hx hpass
  exact hc _ (mem_filter.mpr ⟨mem_univ _,x,hx,rfl⟩)
    (fun j => hpass _ (mem_image_of_mem h (mem_univ j)))

#print axioms joint_detection

end Cyclic.Orders.Joint.Reclose
end
