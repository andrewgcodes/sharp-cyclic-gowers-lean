import OrdersDenomRelativeOpen
import OrdersGowersRelativeDefs
import OrdersFibreExactFourKernelDefs
import OrdersRectExactFourForms

/-! Pad by one zero-polynomial coordinate for each packet direction.
The word may vary with the frequency. Its coefficients enter only
as integral lifts. The common modulus is kept in the outer equality. -/
noncomputable section
namespace Cyclic.Orders.Relative
open Finset
open NearFour (Vec BiAffine)
open NearFour.Exact (InBox)
open scoped Classical
set_option autoImplicit false

variable {p n k d l r m : ℕ}

namespace Opening

def zeroForm (r m : ℕ) : BiAffine r m := ⟨0,0,0,0⟩

lemma zero_eval (x : Vec r) (y : Vec m) : (zeroForm r m).eval x y = 0 := by
  simp [zeroForm,BiAffine.eval]

def stack (P : BiAffine r m) : BiAffine (r+m) (r+m) :=
  NearFour.Exact.Axis.pull P (NearFour.Exact.Axis.fst r m) (NearFour.Exact.Axis.snd r m)

lemma stack_eval (P : BiAffine r m) (x : Vec r) (y : Vec m) (x' : Vec m) (y' : Vec r) :
    (stack P).eval (Fin.append x x') (Fin.append y' y) = P.eval x y := by
  rw [stack,NearFour.Exact.Axis.eval_pull,NearFour.Exact.Axis.fst_append,
    NearFour.Exact.Axis.snd_append]

lemma modulus [NeZero p] {ν ξ : ZMod p} {G : Fin l → ZMod p}
    {w : Fin l → ℤ} (he : ν - ξ = ∑ i, w i • G i) :
    ∃ a : ℤ, (ν.val:ℝ) = (ξ.val:ℝ) + (∑ i, ((G i).val:ℝ)*(w i:ℝ)) + (a:ℝ)*p := by
  have hz : (((ν.val:ℤ) - ((ξ.val:ℤ) + ∑ i, ((G i).val:ℤ)*w i) : ℤ) : ZMod p) = 0 := by
    rw [Int.cast_sub,Int.cast_add,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val,← sub_sub,he]
    apply sub_eq_zero.mpr
    rw [Int.cast_sum]
    exact sum_congr rfl fun i _ => by
      rw [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,zsmul_eq_mul,mul_comm]
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz
  have h := congrArg (fun z : ℤ => (z:ℝ)) ha
  simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_sum] at h
  exact ⟨a,by linarith only [h]⟩

def padded [NeZero p] (U : Vec d) (G : Fin l → ZMod p) : Vec (d+l) :=
  Fin.append U (fun i => ((G i).val:ℝ))

def forms (Q : Fin d → BiAffine r m) (l : ℕ) : Fin (d+l) → BiAffine (r+m) (r+m) :=
  Fin.append (fun j => stack (Q j)) (fun _ => zeroForm (r+m) (r+m))

end Opening
open Opening

theorem Opened.pad [NeZero p] {U : Vec d} {G : Fin l → ZMod p}
    {P : BiAffine r m} {Q : Fin d → BiAffine r m} {x : Vec r} {y : Vec m} {ξ ν : ZMod p}
    (h : Opened k U P Q x y ξ.val) (ht : n ≤ k) (hw : InBox G n (ν-ξ))
    (x' : Vec m) (y' : Vec r) :
    Represents k (padded U G) (stack P) (forms Q l) (Fin.append x x') (Fin.append y' y) ν := by
  obtain ⟨v,hv,hq,he⟩ := h
  obtain ⟨w,hb,hg⟩ := hw
  obtain ⟨a,ha⟩ := modulus hg
  refine ⟨Fin.append v (fun i => (w i:ℝ)),?_,?_,a,?_⟩
  · intro i
    cases i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact hv i
    | right i =>
      rw [Fin.append_right,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
      exact_mod_cast (hb i).trans (Nat.pow_le_pow_right (by decide) ht)
  · intro i
    cases i using Fin.addCases with
    | left i => simpa only [forms,Fin.append_left,stack_eval] using hq i
    | right i => exact ⟨w i,by simp only [forms,Fin.append_right,zero_eval,sub_zero]⟩
  rw [ha,he,stack_eval,Fin.sum_univ_add]
  simp only [padded,Fin.append_left,Fin.append_right]
  ring

theorem packet_width {s : ℕ} (hn : 1 ≤ n) (hd : d ≤ 2^n) (hs : s ≤ 2^n) (hl : l ≤ 2^n) :
    d+s+l ≤ 2^(2*n+1) := by
  have h : 2^(n+2) ≤ (2:ℕ)^(2*n+1) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add] at h
  omega

#print axioms Opened.pad
#print axioms packet_width
end Cyclic.Orders.Relative
end
