import OrdersStarWords
import OrdersRectNearFourCD

/-! Every increment has a polynomial length zero-mass word on
the given historical star. All words are chosen before the seed. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

variable {p n : ℕ} [Fact (Nat.Prime p)]

structure Walk (A : ZMod p → Prop) (n : ℕ) (t : ZMod p) where
  coeff : ZMod p → ℤ
  domain : Supported A coeff
  bound : cost coeff ≤ 2^n
  zero : ∑ a, coeff a = 0
  displacement : eval id coeff = t

theorem walk (A : ZMod p → Prop) (ha : eps n ≤ pr A) (hp : 2^(n+1) ≤ p) (t : ZMod p) :
    Nonempty (Walk A (n+2) t) := by
  let R := fun l t => ∃ w : ZMod p → ℤ, Supported A w ∧ cost w ≤ l*2 ∧ ∑ a, w a = 0 ∧
    eval id w = t
  have hz : R 0 0 := ⟨0,by simp [Supported],by simp [cost],by simp,by simp [eval]⟩
  have hstep : ∀ l x y z, R l x → A y → A z → R (l+1) (x+(y-z)) := by
    rintro l x y z ⟨w,hw,hc,hs,hx⟩ hy hz'
    refine ⟨w-step z y,hw.sub (step_domain hz' hy),(cost_sub _ _).trans ?_,?_,?_⟩
    · have := step_cost z y
      omega
    · simp only [Pi.sub_apply,sum_sub_distrib,hs,step_zero,sub_zero]
    rw [eval_diff,hx,eval_step,id_eq,id_eq]
    abel
  obtain ⟨w,hw,hc,hs,hx⟩ := NearFour.Three.cover_induction A ha hp R hz hstep t
  exact ⟨⟨w,hw,by rw [show n+2 = n+1+1 from rfl,pow_succ];exact hc,hs,hx⟩⟩

#print axioms walk
end Cyclic.Orders.Joint.Menu
end
