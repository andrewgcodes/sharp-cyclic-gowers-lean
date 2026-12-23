import OrdersActivation
import OrdersActivationTensor

/-! Quantitative costs for the three measured alphabets. The
number of new generators retains the hidden rank exponent.
Bounded letter tests charge both the scalar and the expansion
into actual letters. -/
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

open Cyclic.Orders.Joint.Drift (Space step real)
open Cyclic.Orders.Joint.Activation (fill take live)
open NearFour.Metric (Close)
namespace Return.Anchored
variable {p : ℕ} [Fact (Nat.Prime p)] {H m n l w g x j k A J K t b : ℕ}
    {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}
    {Z : Return H m n l w g x j D F} (Y : Z.Anchored k A J K t b)
    {I : Type} [Fintype I] {d : ℕ}
open Cyclic.Orders.Joint.Activation (ListData)

theorem alphabet_cost (C W b : ℕ) (hb : 1 ≤ b) :
    ∃ N, ∀ t ≥ N, (W+2*C+7)*(C*t^(b+1))+1 ≤ ((2:ℕ)^(t^b))^3 := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1
    (NearFour.Extract.eventually_small ((W+2*C+7)*C+1) (b+1))
  refine ⟨max 2 N,fun t ht => ?_⟩
  have h := hN t (le_of_max_le_right ht)
  have h₁ : t ≤ t^b := Nat.le_self_pow (Nat.ne_of_gt hb) _
  have h₂ := Nat.one_le_pow (b+1) t (by omega)
  rw [add_mul _ 1,one_mul,mul_assoc] at h
  rw [← pow_mul]
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (show t ≤ t^b*3 by omega))
  omega

theorem sizes (W C t b : ℕ) (ht : 2 ≤ t) (hd : m = C*t^(b+1))
    (hw : w = W*t^b) (hn : n = C*t^b) (hH : H = t^b) (hb : 1 ≤ b)
    (h : (W+2*C+7)*(C*t^(b+1))+1 ≤ ((2:ℕ)^(t^b))^3) (i : Fin 3) :
    ∃ R ≤ ((W+2*C+7)*C)*t^(b+1),
      Nonempty (ListData (fun e : Y.LetterAt i => e.value) H R) := by
  have h₀ : 2 ≤ H := ht.trans ((Nat.le_self_pow (Nat.ne_of_gt hb) t).trans_eq hH.symm)
  obtain ⟨s,hs,L⟩ := Y.short_list i h₀ (B:=W+2*C)
    (by rw [hw,hn,hH,add_mul,mul_assoc])
    (by rw [hd,hH];exact h)
  refine ⟨_,?_,L⟩
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (hs.trans_eq hd)

theorem length_budget {R L q N : ℕ} (hR : R ≤ 2^H)
    (hz : L ≤ R * 2^q) (hp : H+H+q+1 ≤ N) (hc : d ≤ 2^(2*H)) :
    2^H * L + d ≤ 2^N := by
  have h := Nat.mul_le_mul_left (2^H) (hz.trans (Nat.mul_le_mul_right _ hR))
  rw [← pow_add,← pow_add] at h
  have he : d ≤ 2^(H+(H+q)) := hc.trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact (Nat.add_le_add h he).trans ((show 2^(H+(H+q)) + 2^(H+(H+q)) =
    (2:ℕ)^(H+(H+q)+1) by rw [pow_succ,mul_two]).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega)))

#print axioms sizes
#print axioms length_budget
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
