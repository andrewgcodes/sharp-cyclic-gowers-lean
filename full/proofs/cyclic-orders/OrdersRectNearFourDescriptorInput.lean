import OrdersLayersNearFourGateBridge
import OrdersUnitsNearFourGateCost
import OrdersGowersNearFour
import OrdersOrderedMass

/-! Put the visible variables of a row or a pair on the unprocessed
axes, and bound the gate cost before fixing the prime. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Descriptor
open Gowers.Glue
open Sharp (eps)
set_option autoImplicit false

variable {b A t r s d p n : ℕ}

def charge (A : ℕ) := 24*(2*(A+A)+4)
lemma charge_pos (A : ℕ) : 1 ≤ charge A := by unfold charge; omega
lemma charge_le (A : ℕ) : A ≤ charge A := by unfold charge; omega

lemma dim_le (_hb : 1 ≤ b) (ht : 2 ≤ t) (h : r ≤ A*t^b) : r ≤ A*t^(b+1) :=
  h.trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))

lemma cost_bound (hb : 1 ≤ b) (ht : 2 ≤ t) (hr : r ≤ A*t^b) (hs : s ≤ A*t^b)
    (hd : d ≤ A*t^(b+1)) :
    Gate.cost (r+s) d ((2:ℝ)^(A*t^b)) ≤ 2^(charge A*t^b) := by
  have h₁ : r+s ≤ (A+A)*t^(b+1) := by
    rw [add_mul]
    exact Nat.add_le_add (dim_le hb ht hr) (dim_le hb ht hs)
  have h₂ : d ≤ (A+A)*t^(b+1) := hd.trans (Nat.mul_le_mul_right _ (by omega))
  have hsize := Gate.poly_size hb ht h₁ h₂
  let a := 2*(A+A)+4
  have hn : 2 ≤ a*t^b :=
    (ht.trans (Nat.le_self_pow (by omega) _)).trans (Nat.le_mul_of_pos_left _ (by unfold a; omega))
  rw [charge,mul_assoc]
  exact Gate.cost_le hn ((show r+s ≤ r+s+d+2 by omega).trans hsize)
    ((show d ≤ r+s+d+2 by omega).trans hsize)
    (one_le_pow₀ (by norm_num))
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (by omega)))

lemma vec_norm {x : Vec r} {R : ℝ} (hr : 0 ≤ R) (h : ∀ i, |x i| ≤ R) : ‖x‖ ≤ R :=
  (pi_norm_le_iff_of_nonneg hr).mpr (fun i => (Real.norm_eq_abs _).le.trans (h i))

lemma visible_norm (x : Vec r) (y : Vec s) {R : ℝ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖Fin.append x y‖ ≤ R := by
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hx)).mpr ?_
  intro i
  cases i using Fin.addCases with
  | left j => rw [Fin.append_left];exact (norm_le_pi_norm _ j).trans hx
  | right j => rw [Fin.append_right];exact (norm_le_pi_norm _ j).trans hy

variable [NeZero p]

def atCoord (i : Fin d) : X p d →+ ZMod p := AddMonoidHom.mk' (fun a => a i) (fun _ _ => rfl)

lemma one_affine {Z : ZMod p → Vec r} (hz : Lifts n Z) :
    AffineLift (fun a : X p 1 => Z (a 0)) := hz.affineLift.comp (atCoord 0)

lemma two_affine {Z : ZMod p → Vec r} {Y : ZMod p → Vec s} (hz : Lifts n Z) (hy : Lifts n Y) :
    AffineLift (fun a : X p 2 => Fin.append (Z (a 0)) (Y (a 1))) :=
  (hz.affineLift.comp (atCoord 0)).append (hy.affineLift.comp (atCoord 1))

lemma one_mass (U : ZMod p → Prop) :
    Cube.pr (fun a : X p 1 => U (a 0)) = Cube.pr U :=
  Ordered.pr_bij (Spectrum.vecOne p).symm U

lemma two_mass (U : ZMod p × ZMod p → Prop) :
    Cube.pr (fun a : X p 2 => U (a 0,a 1)) = Cube.pr U :=
  Ordered.pr_bij (Spectrum.vecTwo p).symm U

lemma normalized (u : ZMod p) {v : ℝ} (h : (u.val:ℝ)/p = v) :
    (p:ℝ)*v = u.val := by
  rw [← h,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne p))]

#print axioms cost_bound
#print axioms two_affine
end Cyclic.Orders.NearFour.Descriptor
end
