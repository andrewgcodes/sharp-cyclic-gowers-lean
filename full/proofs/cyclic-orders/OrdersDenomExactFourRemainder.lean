import OrdersDenomExactFourSquares

/-! Keep the small axes for the two tests. Record every exceptional
coordinate as a fractional gate plus its signed integer part. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Sharp (eps)
open Finset
open scoped Classical
set_option autoImplicit false
variable {p d l r s t A B C : ℕ}

def Component (A t : ℕ) (D : ZMod p × ZMod p → Prop) (q : ZMod p → ZMod p → ℝ)
    (Z : ZMod p → Vec r) (Y : ZMod p → Vec s) : Prop :=
  ∃ (d e : ℕ) (U : Vec d) (W : Vec e) (P : BiAffine r s) (Q : Fin d → BiAffine r s),
    d ≤ A*t^8 ∧ e ≤ A*t^10 ∧ Refined (A*t^8) D q Z Y U W P Q

namespace Periods
variable {U : Vec d} {D : ZMod p × ZMod p → Prop}
  {q : ZMod p → ZMod p → ℝ} {Z : ZMod p → Vec r} {Y : ZMod p → Vec s}
  {v : ZMod p → ZMod p → Vec d}

def ordinary (t : ℕ) {n : ℕ} (F : Frame n B U l) (v : ZMod p → ZMod p → Vec d)
    (a x : ZMod p) := subsetVec (exceptional t F)ᶜ (F.axis (v a x))

lemma ordinary_bound {n : ℕ} (F : Frame n B U l) (t : ℕ) {a x : ZMod p}
    (hx : ‖v a x‖ ≤ (2:ℝ)^n) (i) : |ordinary t F v a x i| ≤ (2:ℝ)^(t^9) := by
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

lemma gate_cost (ht : 2 ≤ t) (hl : l ≤ A*t^9) (hC : B+2*A+1 ≤ C) :
    B*t^9 + 2*l + 1 ≤ C*t^10 := by
  have ht' : 1 ≤ t^9 := Nat.one_le_pow _ _ (by omega)
  refine le_trans ?_ (Nat.mul_le_mul hC (Nat.pow_le_pow_right (by omega : 0 < t)
    (by decide : 9 ≤ 10)))
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2 A,one_mul]
  omega

theorem residual (ht : 2 ≤ t) (hd : d ≤ A*t^9) (hC : B+2*A+1 ≤ C)
    (F : Frame (A*t^8) (B*t^17) U l) (P : BiAffine r s) (Q : Fin d → BiAffine r s)
    (hv : ∀ a x, D (a,x) → ‖v a x‖ ≤ (2:ℝ)^(A*t^8))
    (hc : ∀ a x, D (a,x) → ∀ i, ∃ z : ℤ, v a x i - (Q i).eval (Z a) (Y x) = z)
    (he : ∀ a x, D (a,x) → q a x = P.eval (Z a) (Y x) + dot U (v a x)) :
    Component C t D (fun a x => q a x -
      dot (subsetVec (exceptional t F)ᶜ F.weight) (ordinary t F v a x)) Z Y := by
  let S := exceptional t F
  obtain ⟨e,he',W,hW⟩ := split_integers ht F
  have hS : S.card ≤ C*t^8 := (exceptions ht F).trans (Nat.mul_le_mul_right _ (by omega))
  have hl := gate_cost ht (F.size.trans hd) hC
  refine ⟨S.card,e,subsetVec S F.weight,W,P,fun i => forms F Q (idx S i),hS,he'.trans hl,?_⟩
  intro a x hx
  let y := F.axis (v a x)
  obtain ⟨z,hz,hz'⟩ := hW _ (hv _ _ hx)
  refine ⟨fun i => Int.fract (y (idx S i)),z,?_,?_,?_,?_⟩
  · intro i
    rw [abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le.trans (one_le_pow₀ (by norm_num))
  · intro i
    obtain ⟨m,hm⟩ := forms_congr F Q (hc a x hx) (idx S i)
    refine ⟨m - ⌊y (idx S i)⌋,?_⟩
    dsimp only [Int.fract,y]
    rw [Int.cast_sub,← hm]
    ring
  · intro i
    exact (hz i).trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_mul_of_pos_left _ (by omega : 0<C)))
  dsimp only [ordinary]
  change Denom.Exact.ev F.weight (mask S (F.axis (v a x))) = _ at hz'
  rw [he _ _ hx,F.recover,partition S,restricted_sum S,hz']
  change P.eval (Z a) (Y x) +
      (dot (subsetVec Sᶜ F.weight) (subsetVec Sᶜ y) +
        (dot (subsetVec S F.weight) (fun i => Int.fract (y (idx S i))) + _)) -
        dot (subsetVec Sᶜ F.weight) (subsetVec Sᶜ y) = _
  rw [dot_apply (subsetVec S F.weight)]
  abel

#print axioms residual
end Periods
end Cyclic.Orders.NearFour.Exact
end
