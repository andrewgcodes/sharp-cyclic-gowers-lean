import SharpGowersSectionDefs
import GowersCore

/-!
Every second derivative transforms by a constant character. A third
derivative is periodic in its base, and changing any direction lift
multiplies it only by a unit scalar independent of that base.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate Matrix
namespace Cyclic.Sharp.Lifted
set_option autoImplicit false

variable {d m : ℕ}

variable {M : Mat d m} {P : Z d → Cover d m → ℝ} {Q : Cover d m → ℂ}

open Gowers (delta)
open Finset

def phaseFun (P : Z d → Cover d m → ℝ) (n : Z d) (x : Cover d m) :=
  Gowers.e (P n x)

def secondPhase (P : Z d → Cover d m → ℝ) (a b : Cover d m) (n : Z d) :=
  delta a (delta b (phaseFun P n)) 0

theorem phase_alt (j : ℕ) (x : ℝ) :
    Gowers.twist j (Gowers.e x) = Gowers.e (-((-1:ℝ)^(3+j)*x)) := by
  rw [pow_add,show (-1:ℝ)^3 = -1 by norm_num,neg_one_mul,neg_mul,neg_neg,Gowers.twist]
  rcases Nat.mod_two_eq_zero_or_one j with he|he
  · have h := Nat.even_iff.mpr he
    rw [if_pos he,h.neg_one_pow,one_mul]
  · have h := Nat.odd_iff.mpr he
    rw [if_neg (by omega),h.neg_one_pow,neg_one_mul,Gowers.e_neg]

theorem phase_sum {α : Type} [Fintype α] (g : α → ℝ) :
    Gowers.e (∑ i, g i) = ∏ i, Gowers.e (g i) := by
  simp only [Gowers.e,Complex.ofReal_sum,mul_sum,Complex.exp_sum]

theorem phase_norm (P : Z d → Cover d m → ℝ) (a b x : Cover d m) (n : Z d) :
    ‖delta a (delta b (phaseFun P n)) x‖ = 1 := by
  simp only [delta,phaseFun,norm_mul,Complex.norm_conj,Twist.phase_norm,one_mul]

theorem secondPhase_norm (P : Z d → Cover d m → ℝ) (a b : Cover d m) (n : Z d) :
    ‖secondPhase P a b n‖ = 1 := phase_norm _ _ _ _ _

theorem unit_right {z : ℂ} (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [mul_comm,Twist.unit_cancel hz]

theorem delta_swap {G : Type} [AddCommGroup G] (a b : G) (f : G → ℂ) :
    delta a (delta b f) = delta b (delta a f) := by
  funext x
  simp only [delta,map_mul,Complex.conj_conj,add_right_comm x a b]
  ring

namespace Data
variable (h : Data M P Q)
include h

theorem phase_third (n : Z d) (z a b x : Cover d m) :
    delta z (delta a (delta b (phaseFun P n))) x = 1 := by
  let v : Fin 3 → Cover d m := Fin.cons z (Fin.cons a (Fin.cons b (fun _ : Fin 0 => 0)))
  have he : Gowers.cube (fun _ => phaseFun P n) v x = 1 := by
    unfold Gowers.cube phaseFun
    simp only [phase_alt, ← phase_sum, sum_neg_distrib]
    have ht := (h.degree n x v).alternating (by decide : 2 < 3)
    change (∑ w : Finset (Fin 3), (-1:ℝ)^(3+w.card) * P n (Gowers.vertex v x w)) = 0 at ht
    rw [ht,neg_zero,Twist.phase_zero]
  unfold v at he
  simp only [Gowers.cube_cons,Gowers.cube_zero] at he
  exact he

theorem phase_constant (n : Z d) (a b x : Cover d m) :
    delta a (delta b (phaseFun P n)) x = secondPhase P a b n := by
  have he := h.phase_third n x a b 0
  rw [delta, zero_add] at he
  let v := delta a (delta b (phaseFun P n))
  change v x = v 0
  have hc : v 0 * conj (v x) = 1 := he
  calc
    _ = v 0 * conj (v x) * v x := by rw [hc,one_mul]
    _ = _ := by rw [mul_assoc, Twist.unit_cancel (phase_norm _ _ _ _ _),mul_one]

theorem second_shift (a b x : Cover d m) (n : Z d) :
    delta a (delta b Q) (x+lattice M n) = secondPhase P a b n * delta a (delta b Q) x := by
  rw [← h.phase_constant n a b x]
  have ht (y u : Cover d m) : y + lattice M n + u = y+u+lattice M n := by abel
  simp only [delta,ht,h.transform,phaseFun,map_mul,Complex.conj_conj]
  ring

theorem periodic3 (z a b x : Cover d m) (n : Z d) :
    delta z (delta a (delta b Q)) (x+lattice M n) = delta z (delta a (delta b Q)) x := by
  rw [delta,add_right_comm x (lattice M n) z,h.second_shift,h.second_shift,map_mul]
  conv_rhs => rw [delta]
  linear_combination delta a (delta b Q) x * conj (delta a (delta b Q) (x+z)) *
    unit_right (secondPhase_norm P a b n)

theorem change_first (z a b x : Cover d m) (n : Z d) :
    delta (z+lattice M n) (delta a (delta b Q)) x =
      conj (secondPhase P a b n) * delta z (delta a (delta b Q)) x := by
  rw [delta,← add_assoc,h.second_shift,map_mul]
  conv_rhs => rw [delta]
  ring

theorem directions_congr {z a b z' a' b' : Cover d m}
    (hz : Ext.lift M z' = Ext.lift M z)
    (ha : Ext.lift M a' = Ext.lift M a) (hb : Ext.lift M b' = Ext.lift M b) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x,
      delta z' (delta a' (delta b' Q)) x = c * delta z (delta a (delta b Q)) x := by
  obtain ⟨n,rfl⟩ := same_lift hz
  obtain ⟨j,rfl⟩ := same_lift ha
  obtain ⟨k,rfl⟩ := same_lift hb
  refine ⟨conj (secondPhase P (a+lattice M j) (b+lattice M k) n) *
    (conj (secondPhase P z (b+lattice M k) j) * conj (secondPhase P a z k)),?_,?_⟩
  · simp only [norm_mul,Complex.norm_conj,secondPhase_norm,one_mul]
  intro x
  rw [h.change_first,delta_swap z (a+lattice M j),h.change_first,delta_swap z (b+lattice M k),
      delta_swap a (b+lattice M k), h.change_first,delta_swap b a,delta_swap b z,delta_swap a z]
  ring

end Data
#print axioms Data.periodic3
#print axioms Data.directions_congr
end Cyclic.Sharp.Lifted
