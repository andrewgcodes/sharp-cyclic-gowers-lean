import OrdersActivationCount

/-! The size estimate for all mixed presentations on the actual
fifth-norm graph, with every polynomial threshold chosen before
the prime cycle. -/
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

open Cyclic.Orders.Joint.Response.Board.Chosen.Clocks (total)
open Scale (horizon room)
open Cyclic.Orders.Joint.Response.Return.Anchored (constant)
open Gowers
open Gowers.Glue (unit)
open Filter

lemma threshold_both (b : ℕ) (hb : 1 ≤ b) (J G : ℕ) :
    ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
      total J t b ≤ 2^(t^b) ∧ G*t^(2*b+2) ≤ 2^(t^b) := by
  apply eventually_atTop.1
  filter_upwards [NearFour.Extract.eventually_small (J+J) (b+1),
    NearFour.Extract.eventually_small G (2*b+2)] with t h₁ h₂
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_self_pow (Nat.ne_of_gt hb) t)
  rw [add_mul] at h₁
  exact ⟨h₁.trans h,h₂.trans h⟩

set_option maxHeartbeats 1400000 in
theorem fifth_alphabet (b : ℕ) (hb : 1 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
    ∃ C L K : ℕ, 1 ≤ C ∧ 1 ≤ L ∧ 1 ≤ K ∧
    ∀ W H : ℕ, ∃ J : ℕ, 1 ≤ J ∧ ∀ T : ℕ, ∃ G N : ℕ, 1 ≤ G ∧
    ∀ t : ℕ, 2 ≤ t → N ≤ t → ∃ M : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], M ≤ p →
    ∀ {f : ZMod p → ℝ}, unit f → eps (A*t^b) ≤ U 5 (fun x => (f x:ℂ)) →
    ∃ E ξ, Triple (Spectrum.cost 2*(A*t^b)) f E ξ ∧
      let R := room C W H (draws b)
      let g := horizon T R
      ∃ Z : Return (t^b) (C*t^(b+1)) (C*t^b) (L*t^b) (W*t^b)
          (g*t^b) (draws b) (G*t^(2*b+2)) (E ∘ toSteps p) (fun z => ((ξ (toSteps p z)).val:ℝ)/p),
        ∃ Y : Z.Anchored (T*t^b) R J K t b,
        ∃ S : Finset ℝ, S.card ≤ 2^(constant J K g G*t^(3*b+2)) ∧
        ∀ {I : Type} [Fintype I] (s : I → Y.Symbol)
          (P : ∀ i, Return.Anchored.Symbol.Input s i)
          (u : I → ℤ), cost u ≤ 2^(H*t^b) →
          eval (Return.Anchored.Symbol.mixedBlock P) u = 0 →
          eval (fun j => (s j).out) u ∈ S := by
  obtain ⟨C,L,K,hC,hL,hK,h⟩ := fifth_anchors b hb A ha
  refine ⟨C,L,K,hC,hL,hK,fun W H => ?_⟩
  obtain ⟨J,hJ,h'⟩ := h W H
  refine ⟨J,hJ,fun T => ?_⟩
  obtain ⟨G,N,hG,h''⟩ := h' T
  obtain ⟨N',h₀⟩ := threshold_both b hb J G
  refine ⟨G,max N N',hG,fun t ht hn => ?_⟩
  obtain ⟨M,hM⟩ := h'' t ht (le_of_max_le_left hn)
  refine ⟨M,?_⟩
  intro p _ hp f hf hu
  obtain ⟨E,ξ,he,Z,⟨Y⟩⟩ := hM hp hf hu
  obtain ⟨h₁,h₂⟩ := h₀ t (le_of_max_le_right hn)
  have h₃ := Scale.room_le C W H (draws b) (Nat.one_le_pow b t (by omega))
  have hk := Scale.fits_clock T (room C W H (draws b)) (Nat.one_le_pow b t (by omega))
  refine ⟨E,ξ,he,Z,Y,?_⟩
  exact Y.count_all ht le_rfl rfl Z.common (h₃.2.2.trans hk.2.2)
    ((Nat.le_add_right _ 4).trans hk.1) hk.2.2 h₁ (Z.common.trans h₂)

#print axioms fifth_alphabet
end Cyclic.Orders.Joint.Response
end
