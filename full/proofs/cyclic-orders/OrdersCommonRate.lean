import OrdersPilotRelations

/-! The ordinary width and domain losses at this stage are
chosen before the recurrence threshold and the two signed word
horizons. -/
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

open NearFour.Slope (Gap)
open Cyclic.Orders.Joint.Probe (Net allRelations tolerance allCorners)
open Cyclic.Orders.Joint.Response.Board.Chosen.Clocks (probeCost total bits)
namespace Scale
variable {b t C L H M K W G A d p : ℕ}


def density (C L : ℕ) := L+3*(2*(C+C+L+1)+4)+1

def room (C W A d : ℕ) := d*(C+1)+(W+C)+A

def horizon (T G : ℕ) := T+G+5

lemma density_le (C L : ℕ) (hH : 1 ≤ H) :
    L*H+3*(2*(C*H+C*H+L*H+1)+4)+1 ≤ density C L * H := by
  simp only [density,add_mul,mul_assoc,one_mul]
  omega

lemma room_le (C W A d : ℕ) (hH : 1 ≤ H) :
    d*(C*H+1) ≤ room C W A d*H ∧ W*H+C*H ≤ room C W A d*H ∧
    A*H ≤ room C W A d*H := by
  have h := Nat.mul_le_mul_left d
    (show C*H+1 ≤ (C+1)*H by rw [add_mul,one_mul]; omega)
  simp only [room,add_mul,mul_assoc,one_mul] at h ⊢
  omega

lemma large_clock (C d : ℕ) :
    ∃ N, ∀ H ≥ N, d*(C*H+1)+1 ≤ 2^H := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1
    (NearFour.Extract.eventually_small (d*(C+1)+1) 1)
  refine ⟨max 1 N,fun H hH => ?_⟩
  have hh := hN H (le_of_max_le_right hH)
  have h := Nat.mul_le_mul_left d
    (show C*H+1 ≤ (C+1)*H by rw [add_mul,one_mul];omega)
  rw [pow_one,add_mul _ 1 H,one_mul,mul_assoc d] at hh
  omega

theorem fits_clock (T G : ℕ) (hH : 1 ≤ H) :
    T*H+4 ≤ horizon T G*H ∧ H+(T*H+2) ≤ horizon T G*H ∧ G*H ≤ horizon T G*H := by
  rw [horizon,add_mul,add_mul]
  omega

lemma probe_rate (K : ℕ) (ht : 2 ≤ t) (b : ℕ) :
    probeCost K t b ≤ (64*K+21)*t^b := by
  have h : 1 ≤ t^b := Nat.one_le_pow _ _ (by omega)
  unfold probeCost Probe.loss
  rw [add_mul (64*K) 21,mul_assoc 64 K]
  omega

def netRate (J K : ℕ) := (J+J)*(J+J+(64*K+21)+2)

theorem net_bits (J K : ℕ) (ht : 2 ≤ t) (b : ℕ) :
    bits J K t b ≤ netRate J K*t^(3*b+2) := by
  have h := probe_rate K ht b
  have ht' := Nat.pow_le_pow_right (show 0 < t by omega)
    (show b ≤ 2*b+1 by omega)
  have h₀ : 1 ≤ t^(2*b+1) := Nat.one_le_pow _ _ (by omega)
  have hc := h.trans (Nat.mul_le_mul_left _ ht')
  rw [bits,total,netRate,show 3*b+2=b+1+(2*b+1) by omega,pow_add t (b+1)]
  rw [mul_mul_mul_comm,add_mul J J,add_mul _ 2,add_mul _ (64*K+21),add_mul J J]
  exact Nat.mul_le_mul_left _ (by omega)

end Scale
end Cyclic.Orders.Joint.Response
end
