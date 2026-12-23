import SharpControlDefs
import ControlPeriod
import ControlPeriodChar
import CoordRealize

/-!
# Sharp dimension under the period change

The translated test is evaluated on a complete block of representatives.
In particular the prime lattice need not act on the new cover. The
pre-suspension readout is never divided by its Lipschitz bound.
-/
noncomputable section
namespace Cyclic.Sharp.Transfer
open Coord Gowers Control.Period
open scoped BigOperators ComplexConjugate
set_option autoImplicit false
variable {N p d D : ℕ} {L : ℝ}

def cost (D : ℕ) (L : ℝ) := max 8 ((1+1+L)*(1+(D:ℝ)+2)^1248)

lemma cost_one (D : ℕ) (L : ℝ) : 1 ≤ cost D L :=
  le_trans (by norm_num : (1:ℝ) ≤ 8) (le_max_left _ _)

lemma cost_le (hd : d ≤ D) (hL : 0 ≤ L) :
    (1+1+L)*(1+(d:ℝ)+2)^1248 ≤ cost D L := by
  refine le_trans ?_ (le_max_right _ _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (by positivity)
    (add_le_add_left (add_le_add_right (Nat.cast_le.mpr hd) _) _) _

/-- In this predicate g includes the complex conjugation in the correlation. -/
def Periodic {N : ℕ} [NeZero N] (D : ℕ) (B : ℝ) (g : ZMod N → ℂ) : Prop :=
  ∃ d ≤ D, ∃ G : Model d, G.Realized ∧ ∃ u, G.Linear N u ∧
    ∃ F, G.Decoder 1 B F ∧ ∀ x, conj (F (G.orbit u x)) = g x

lemma circle_rat : circle.Rationality 2 := by
  have he (x y : Vec 1) : circle.comm x y = 0 := by
    rw [Model.comm,show circle.mul x y = circle.mul y x from add_comm _ _,Model.mul_inv]
  intro i j k
  exact ⟨0,by simp [Model.bracket,he],by decide,by decide⟩

lemma suspended_realized {G : Model d} (hr : G.Rationality 2) (hp : G.PresentationHeight 2) :
    (H G).Realized :=
  (H G).realized (rationality (by decide) le_rfl hp hr) (presentation (by decide) hp)

variable [NeZero N]

lemma character (D : ℕ) (L : ℝ) (a : ZMod N) :
    Periodic (1+3*D) (cost D L) (chi a) := by
  have he : (2:ℝ)^3 ≤ cost D L :=
    (by norm_num : (2:ℝ)^3 ≤ 8).trans (le_max_left _ _)
  refine ⟨1,by omega,circle,circle.realized circle_rat (circle_height _),_,
    frequency_linear (-a),angle,decoder_weaken angle_decoder he,fun x => ?_⟩
  rw [angle_chi,chi_neg_left,starRingEnd_self_apply]

lemma block_lt (m : Fin (copies N p)) (x : ZMod N) :
    x.val + N*m.val < p := by
  have h := Nat.mul_le_mul_left N m.isLt
  rw [Nat.mul_succ] at h
  have := copies_upper N p
  have := x.val_lt
  omega

lemma Lifted.bound {g : ZMod p → ℂ} (hg : Lifted D L g) (x : ZMod p) : ‖g x‖ ≤ 1 := by
  obtain ⟨_,_,_,_,_,_,_,_,hF,he⟩ := hg
  rw [← he]
  exact hF.1 _

lemma Lifted.pull [NeZero p] {g : ZMod p → ℂ} (hg : Lifted D L g) (hL : 0 ≤ L)
    (t : ZMod N) (m : Fin (copies N p)) :
    Periodic (1+3*D) (cost D L) (pullTest t m.val (fun y => conj (g y))) := by
  obtain ⟨d,hd,G,hr,hp,u,hu,F,hF,he⟩ := hg
  obtain ⟨v,F',hv,hF',hv'⟩ := suspend hu (by decide : 1 ≤ 2) hp hF hL circle_cut t (N*m.val)
  refine ⟨_,(dim_bound G).trans (by omega),_,suspended_realized hr hp,v,hv,F',
    decoder_weaken hF' (cost_le hd hL),fun x => ?_⟩
  have hw := he (↑((x-t).val + N*m.val) : ZMod p)
  rw [ZMod.val_natCast_of_lt (block_lt m (x-t)),Nat.cast_add] at hw
  rw [hv',hw,map_mul,Complex.conj_ofReal]
  rfl

#print axioms suspended_realized
#print axioms character
#print axioms Lifted.pull
end Cyclic.Sharp.Transfer
