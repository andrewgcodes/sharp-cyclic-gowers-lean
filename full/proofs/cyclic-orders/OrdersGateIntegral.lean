import OrdersGateSum

/-! Use the short residues and bounded remainder together.
On every test the result maps to the original target value. -/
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

theorem integral_lift (hr : r ≤ 2^a) (R : Represents A F B u n a) (hf : F o = 0)
    (v : I → Vec d) (hv₀ : v o = 0) (hv : ∀ i, ‖v i‖ ≤ limit a)
    (he : ∀ w, Tests A n w → eval v w = P.remainder (realZ (u w))) :
    ∃ g : I → Vec d, g o = 0 ∧ (∀ i, ‖g i‖ ≤ cap a) ∧
      ∀ w, Tests A n w → ∃ t : Z d, read B t = eval F w ∧ realZ t = eval g w := by
  obtain ⟨f,hf₀,hf₁,hf₂⟩ := P.residue F hf
  refine ⟨P.combine v f,by simp [combine,hv₀,hf₀],P.combine_le hr hv hf₁,?_⟩
  intro w hw
  obtain ⟨t,ht,he'⟩ := P.restore (u w) (fun i => eval (f i) w)
    (fun i => hf₂ i w (u w) (R.match_word w hw))
  refine ⟨t,ht.trans (R.match_word w hw).symm,?_⟩
  rw [combine_eval,he w hw,he']

#print axioms integral_lift
end Frame
end Cyclic.Orders.Joint.Gate
end
