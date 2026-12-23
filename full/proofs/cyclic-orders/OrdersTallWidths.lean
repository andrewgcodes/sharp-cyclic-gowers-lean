import OrdersTallFrame

/-! The product bound limits the number of large
widths. A volume count bounds the untested directions
in the moderate part. -/
noncomputable section
namespace Cyclic.Orders.Joint.Tall
open Finset
open NearFour (Vec Lifts Freiman Separate BiAffine)
open NearFour.Exact
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
open Module
open NearFour.Exact.Periods
variable [Scale] {d m l n t B : ℕ} {U : Vec d}


def exceptional (t : ℕ) (F : Frame n B U l) := univ.filter (fun i => 2^(t^wordExp) ≤ F.width i)

lemma exceptions (ht : 2 ≤ t) (F : Frame n (B*t^entropyExp) U l) :
    (exceptional t F).card ≤ B*t^labelExp := by
  let S := exceptional t F
  have hp : (2^(t^wordExp))^S.card ≤ 2^(B*t^entropyExp) := by
    rw [← prod_const]
    refine (prod_le_prod' (fun i hi => ((mem_filter.mp hi).2).trans
      (Nat.le_add_left (F.width i) 2))).trans ?_
    refine le_trans ?_ F.product
    exact prod_le_prod_of_subset_of_one_le (subset_univ _) (fun _ _ => Nat.zero_le _)
      (fun _ _ _ => by omega)
  rw [← pow_mul] at hp
  apply Nat.le_of_mul_le_mul_left _ (show 0 < t^wordExp by positivity)
  exact ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hp).trans_eq (by rw [show t^entropyExp=t^labelExp*t^wordExp from pow_add ..];ring)

variable {p : ℕ} {D : ZMod p × ZMod p → Prop} {v : ZMod p → ZMod p → Vec d}
def ordinary (t : ℕ) {n : ℕ} (F : Frame n B U l) (v : ZMod p → ZMod p → Vec d)
    (a x : ZMod p) := subsetVec (exceptional t F)ᶜ (F.axis (v a x))

lemma ordinary_bound {n : ℕ} (F : Frame n B U l) (t : ℕ) {a x : ZMod p}
    (hx : ‖v a x‖ ≤ (2:ℝ)^n) (i) : |ordinary t F v a x i| ≤ (2:ℝ)^(t^wordExp) := by
  apply (F.bound _ hx _).trans
  have hn := mem_compl.mp (idx_mem (exceptional t F)ᶜ i)
  simp only [exceptional,mem_filter,mem_univ,true_and,not_le] at hn
  exact_mod_cast hn.le

lemma ordinary_separate {n : ℕ} (F : Frame n B U l) (t : ℕ)
    (h : Separate D (fun a x => F.axis (v a x))) : Separate D (ordinary t F v) := by
  constructor
  · intro a i j k l hi hj hk hl he
    ext b
    exact congrFun (h.1 a i j k l hi hj hk hl he) (idx _ b)
  · intro x i j k l hi hj hk hl he
    ext b
    exact congrFun (h.2 x i j k l hi hj hk hl he) (idx _ b)

#print axioms exceptions
#print axioms ordinary_bound
#print axioms ordinary_separate

open NearFour.Exact.Pivot (axis volume)
variable {A : ℕ} {a : Fin m → Fin d} {T : Finset (Fin d → ℤ)}
theorem pivot_count (h : LinearIndependent ℝ (fun j => (Pivot.space T).mkQ (axis (a j))))
    (hm : m ≤ d) (ht : 2 ≤ t) (hd : d ≤ A*t^wordExp)
    (hsize : 2^(t^wordExp*d) ≤ 2^(A*t^entropyExp)*T.card)
    (hb : ∀ v ∈ T, ∀ i, (v i).natAbs ≤ 2^(t^wordExp+1)) :
    m ≤ 4*A*t^labelExp := by
  have hpow := hsize.trans (Nat.mul_le_mul_left _ (volume h hb))
  rw [← pow_add] at hpow
  have he := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  have hr := Nat.pow_le_pow_right (show 0 < t by omega) (show wordExp ≤ entropyExp from Nat.le_add_left _ _)
  have hbound := hd.trans (Nat.mul_le_mul_left A hr)
  have hi : t^wordExp*m ≤ 4*(A*t^entropyExp) := by
    rw [Nat.mul_sub,add_mul] at he
    have h1 := Nat.mul_le_mul_left (t^wordExp+3) hm
    rw [add_mul,add_mul] at h1
    rw [add_mul (t^wordExp) 3 m] at he
    omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < t^wordExp)
  exact hi.trans_eq (by rw [show t^entropyExp=t^labelExp*t^wordExp from pow_add ..];ring)

#print axioms pivot_count

end Cyclic.Orders.Joint.Tall
end
