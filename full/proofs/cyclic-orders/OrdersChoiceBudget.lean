import OrdersChoiceResult

/-! The exponent used for each nomination is independent of
the number of menu columns and of their side length. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts Freiman Separate)
open Menu (eval cost Offer shifted)
open Cyclic.Orders.Joint.Dilation (Seed Covers)
open Denom.Exact (IBox)
open Menu.Plane (width factor)
namespace Scale
variable {b t A G W J H M x : ℕ}

abbrev rangeD (A W x H M : ℕ) :=
  2^(H*(Dilation.budget (letters A W) (tags A W x)*M))

abbrev sizeD (A W x M : ℕ) :=
  2*(Dilation.budget (letters A W) (tags A W x)*M)

lemma big (hH : 1 ≤ H) (hM : H ≤ M) (A W : ℕ) :
    1 ≤ large A W*H ∧ large A W*H ≤ large A W*M ∧
    A*H+3 ≤ large A W*H ∧ A*M ≤ large A W*M ∧ W*H ≤ large A W*H := by
  refine ⟨Nat.mul_pos (by unfold large;omega) hH,Nat.mul_le_mul_left _ hM,?_,
    Nat.mul_le_mul_right _ (by unfold large;omega),Nat.mul_le_mul_right _ (by unfold large;omega)⟩
  rw [large,add_mul,add_mul]
  omega

variable {p : ℕ} [Fact (Nat.Prime p)] {V : Type} [AddCommGroup V] [Module ℝ V]

theorem sampled (B : Board p V (rangeD A W x H M) (sizeD A W x M))
    (hH : 1 ≤ H) (hM : H ≤ M) (hp : rangeD A W x H M < p)
    (hn : B.n = A*H) (hm : B.m = A*M) (hb : B.b = W*H)
    (ht : B.t = H) (hx : B.count = x)
    (R : Seed p (rangeD A W x H M) (sizeD A W x M) → ℕ)
    (U : ∀ σ, Fin (R σ) → V)
    (hc : ∀ z, B.refs.live z →
      4/5 ≤ pr (fun σ => Included (B.columns σ z) (U σ) (cap A W G x*H) H)) :
    ∃ Q : B.Chosen (cap A W G x*H) H, Q.d = R Q.σ := by
  have hL : B.Limit (large A W*H) (large A W*M) := by
    rw [Board.Limit,hn,hm,hb]
    exact big hH hM A W
  refine Board.choose_all (a:=letters A W) (b:=tags A W x) (m:=M) (n:=H)
    B hL ht hH (hH.trans hM) hp ?_ ?_ R U hc
  · rw [hn,hm,hb]
    exact alphabet hH (hH.trans hM)
  rw [Board.fee,hx,tag_eq]

#print axioms sampled
end Scale
end Cyclic.Orders.Joint.Response
end
