import OrdersGateLong

/-! Combine the extended transverse coordinate with
the long responses before bounding values on the input points. -/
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

theorem raw (h : Test.Sparse A z q J) (ho : A o = 0)
    (hk : J+2 ≤ 2^k) (hq : horizon k s ≤ q) (hs : n+2 ≤ s)
    (R : Represents A F B u q a) (hf : F o = 0) :
    ∃ y : I → Vec d, y o = 0 ∧ ∀ w, Tests A n w →
      eval y w = P.remainder (realZ (u w)) := by
  obtain ⟨L,hL⟩ := P.project
  choose! t ht he using P.long_lift h ho hk hq hs R hf
  let y := fun x => L (F x) + ∑ i ∈ P.long, t i x • realZ (P.v i)
  refine ⟨y,?_,?_⟩
  · unfold y
    rw [hf,map_zero,zero_add]
    exact sum_eq_zero fun i hi => by rw [ht i hi,zero_smul]
  intro w hw
  have ha (f g : I → Vec d) : eval (fun x => f x + g x) w = eval f w + eval g w := by
    simp only [eval,smul_add,sum_add_distrib]
  have hn : n ≤ q := by unfold horizon at hq;omega
  unfold y
  rw [ha,Menu.eval_map,(R.restrict hn).match_word w hw,hL,eval_combination,P.split]
  exact congrArg (_ + ·) (sum_congr rfl fun i hi => by rw [he i hi w hw])

#print axioms raw
end Frame
end Cyclic.Orders.Joint.Gate
end
