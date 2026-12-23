import OrdersControlFlagAlign
import OrdersCoordNearFourTent

/-! Recombine the synchronized monomial evaluations modulo integers.
The evaluation points, not the trajectory coefficients, have bounded
size. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Nil Nil.Bin
open Sharp (eps)
open NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

namespace Mask
open Agreement.Multi (flat)
variable {m r d : ℕ}

open Quant (Coeff Whole)
variable {K δ R : ℝ} {x y u v : Vec m} {J E : Coeff (flat m r)}

def piece (J : Coeff (flat m r)) (a : Label r m) (x : Vec m) :=
  point (pull (slice a) x) (portion J x a)

def size (r : ℕ) (R : ℝ) := R^(r+1) * (4*R)^(r+1)

lemma portion_read (J : Coeff (flat m r)) (a : Label r m) (x u : Vec m) :
    Quant.read (base r) (portion J x a) (pull (slice a) u) =
      delta J x a.val * mon a.val.val u := by
  rw [portion,Agreement.Trans.read_term,local_mon]

lemma piece_gap (hR : 1 ≤ R) (hr : (r:ℝ)+1 ≤ R)
    (hk : StepControl r K) (hd : 0 ≤ K*δ) (hs : K*δ < 1/2)
    (hx : integral (u+x)) (hy : integral (v+y)) (hv : ‖v‖ ≤ 2*R)
    (hdist : ‖v-u‖ ≤ K*δ) (a : Label r m)
    (ha : (M r).dist (piece J a x) (piece J a y) ≤ δ) :
    ∃ z : ℤ, |delta J y a.val * mon a.val.val v - delta J x a.val * mon a.val.val u - z| ≤
      size r R * (K*δ) := by
  obtain ⟨b,w,hb,hw,hi,he⟩ := hk (portion_small _ _ _) (portion_small _ _ _) ha
    (by linarith)
  have add (p q : Vec m) : pull (slice a) (p+q) = pull (slice a) p + pull (slice a) q := by
    rw [← sub_neg_eq_add,pull_sub,pull_neg,sub_neg_eq_add]
  have hi₁ := pull_int (slice a) hx
  have hi₂ := pull_int (slice a) hy
  rw [add] at hi₁ hi₂
  have hdir := (pull_norm (slice a) (v-u)).trans hdist
  rw [pull_sub] at hdir
  have hh := align hi₁ hi₂ hi hb hdir hs
  obtain ⟨n,hn⟩ := he _ hi₂
  rw [hh,portion_read,portion_read] at hn
  have hp := read_bound (by linarith : 1 ≤ 2*R) _
    ((pull_norm (slice a) v).trans hv) w hw hd
  change |Quant.read (base r) w _| ≤ ((r:ℝ)+1)^(r+1)*(2*(2*R))^(r+1)*(K*δ) at hp
  refine ⟨-n,?_⟩
  rw [Int.cast_neg,show delta J y a.val * mon a.val.val v -
    delta J x a.val * mon a.val.val u - -(n:ℝ) = Quant.read (base r) w (pull (slice a) v)
    by linarith only [hn]]
  rw [show (2:ℝ)*(2*R) = 4*R by ring] at hp
  unfold size
  exact hp.trans (by gcongr)

lemma integer_gap (hR : 1 ≤ R) (hr : (r:ℝ)+1 ≤ R) (hm : (m:ℝ)+1 ≤ R)
    (hk : StepControl r K) (hd : 0 ≤ K*δ) (hs : K*δ < 1/2) (hJ : Whole (flat m r) J)
    (hx : integral (u+x)) (hy : integral (v+y)) (hv : ‖v‖ ≤ 2*R)
    (hdist : ‖v-u‖ ≤ K*δ) (ha : ∀ a, (M r).dist (piece J a x) (piece J a y) ≤ δ) :
    ∃ z : ℤ, |Quant.read (flat m r) J v - Quant.read (flat m r) J u - z| ≤
      R^r * size r R * (K*δ) := by
  choose z hz using fun a => piece_gap hR hr hk hd hs hx hy hv hdist a (ha a)
  obtain ⟨i,hi⟩ := delta_eq J hJ hx
  obtain ⟨j,hj⟩ := delta_eq J hJ hy
  refine ⟨j-i+∑ a, z a,?_⟩
  rw [hi,hj,Int.cast_add,Int.cast_sub,Int.cast_sum,
    show ∀ a b c d e : ℝ, (a+b)-(c+d)-(a-c+e) = b-d-e by intros;ring,
    ← sum_sub_distrib,← sum_sub_distrib,mul_assoc]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun a _ => hz a)).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]
  have hc : (Fintype.card (Label r m) : ℝ) ≤ ((m:ℝ)+1)^r := by exact_mod_cast count r m
  exact mul_le_mul_of_nonneg_right (hc.trans (pow_le_pow_left₀ (by positivity) hm _))
    (by unfold size;positivity)

lemma phase_gap (hR : 1 ≤ R) (hr : (r:ℝ)+1 ≤ R) (hm : (m:ℝ)+1 ≤ R)
    (hk : StepControl r K) (hd : 0 ≤ K*δ) (hs : K*δ < 1/2) (hJ : Whole (flat m r) J)
    (hE : ∀ a, |E a| ≤ 1) {C : Vec m → ℝ}
    (hc : ∀ z, C z = Quant.read (flat m r) E z + Quant.read (flat m r) J z)
    (hx : integral (u+x)) (hy : integral (v+y)) (hu : ‖u‖ ≤ 2*R) (hv : ‖v‖ ≤ 2*R)
    (hdist : ‖v-u‖ ≤ K*δ) (ha : ∀ a, (M r).dist (piece J a x) (piece J a y) ≤ δ) :
    ‖Gowers.e (C u) - Gowers.e (C v)‖ ≤ 8 * ((R^r+R)*size r R*(K*δ)) := by
  obtain ⟨z,hz⟩ := integer_gap hR hr hm hk hd hs hJ hx hy hv hdist ha
  have ht := read_gap (by linarith : 1 ≤ 2*R) _ _ hv hu E hE
  change _ ≤ ((m:ℝ)+1)^(r+1)*(m*(2*(2*R))^(r+1)*‖v-u‖) at ht
  rw [show (2:ℝ)*(2*R) = 4*R by ring] at ht
  have hb : |Quant.read (flat m r) E v - Quant.read (flat m r) E u| ≤
      R*size r R*(K*δ) := by
    refine ht.trans ?_
    rw [size,show R * (R^(r+1) * (4*R)^(r+1)) * (K*δ) =
      R^(r+1) * (R * (4*R)^(r+1)*(K*δ)) by ring]
    have : (m:ℝ) ≤ R := by linarith
    gcongr
  apply NearFour.Gate.scalar_gap (k := z)
  rw [hc,hc,abs_le]
  rw [abs_le] at hz hb
  constructor <;> linarith only [hz,hb]

#print axioms phase_gap
end Mask
end Cyclic.Orders.Flag
end
