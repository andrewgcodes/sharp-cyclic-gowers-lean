import OrdersGateRepresent

/-! A long dual is already small on the prescribed
representatives. The short word identities are real. -/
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
  {F : I → G} {u : (I → ℤ) → Z d}
namespace Frame
variable (P : Frame B r a)

theorem long_lift (h : Test.Sparse A z q J) (ho : A o = 0)
    (hk : J+2 ≤ 2^k) (hq : horizon k s ≤ q) (hs : n+2 ≤ s)
    (R : Represents A F B u q a) (hf : F o = 0) (i : Fin r) (hi : i ∈ P.long) :
    ∃ t : I → ℝ, t o = 0 ∧ ∀ w, Tests A n w → eval t w = P.c (realZ (u w)) i := by
  obtain ⟨L,hL⟩ := P.character i
  have e (w) (hw : Tests A q w) : quotient (P.c (realZ (u w)) i) =
      eval (fun j => L (F j)) w := by
    rw [Menu.eval_map,R.match_word w hw,hL]
  obtain ⟨t,ht,_,ht'⟩ := Test.circle_lift h ho hk hq hs (fun j => L (F j))
    (by rw [hf,map_zero]) (fun w hw => ⟨_,e w hw,P.small_on_long i hi (R.size w hw)⟩)
  refine ⟨t,ht,?_⟩
  intro w hw
  have hn : n ≤ q := by unfold horizon at hq;omega
  have hw' : Tests A q w := ⟨hw.1.trans (Nat.pow_le_pow_right (by decide) hn),hw.2⟩
  exact ht' w hw _ (e w hw') (P.small_on_long i hi (R.size w hw'))

#print axioms long_lift
end Frame
end Cyclic.Orders.Joint.Gate
end
