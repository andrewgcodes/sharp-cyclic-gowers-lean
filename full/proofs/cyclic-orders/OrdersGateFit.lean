import OrdersGateColumns

/-! Three successive horizons give a lift on the original
domain without further trimming or a new choice of columns. -/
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

def step (k n : ℕ) := horizon k (n+2)
def cost₀ (k n : ℕ) := step k (step k (step k n))

lemma before (k n : ℕ) : n ≤ step k n := by unfold step horizon;omega

theorem Frame.fit (P : Frame B r a) (hr : r ≤ 2^a)
    (h : Test.Sparse A z q J) (ho : A o = 0)
    (hk : J+2 ≤ 2^k) (hq : cost₀ k n ≤ q) (R : Represents A F B u q a) (hf : F o = 0) :
    ∃ (v : I → Vec d) (L : Fin d → Z m →+ ℝ), v o = 0 ∧ Realized A F B v L n (3*a+6) := by
  have h₂ := (before k (step k (step k n))).trans hq
  have h₁ := (before k (step k n)).trans h₂
  obtain ⟨y,hy,h₀⟩ := P.raw h ho hk (s:=step k (step k n)+2) hq le_rfl R hf
  obtain ⟨v,hv₀,hv,he⟩ := P.rescale (h.restrict h₂) ho hk (s:=step k n+2)
    le_rfl le_rfl hr (R.restrict h₂) y hy h₀
  obtain ⟨g,hg₀,hg,he'⟩ := P.integral_lift hr (R.restrict h₁) hf v hv₀ hv he
  exact columns (h.restrict h₁) ho hk (s:=n+2) le_rfl le_rfl g hg₀ hg he'

theorem fit (h : Test.Sparse A z q J) (ho : A o = 0)
    (hk : J+2 ≤ 2^k) (hq : cost₀ k n ≤ q) (hd : d ≤ 2^k)
    (ha : loss k ≤ a) (R : Represents A F B u q a) (hf : F o = 0) :
    ∃ (v : I → Vec d) (L : Fin d → Z m →+ ℝ), v o = 0 ∧ Realized A F B v L n (3*a+6) := by
  obtain ⟨r,⟨P⟩⟩ := frame B hd ha
  have hka : k ≤ a := (show k ≤ loss k by unfold loss;nlinarith).trans ha
  exact P.fit (P.rank.trans (hd.trans (Nat.pow_le_pow_right (by decide) hka))) h ho hk hq R hf

#print axioms Frame.fit
#print axioms fit
end Cyclic.Orders.Joint.Gate
end
