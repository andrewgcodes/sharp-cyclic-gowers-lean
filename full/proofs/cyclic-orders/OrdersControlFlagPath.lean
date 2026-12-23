import OrdersControlFlagRound
import OrdersControlFlagStep
import OrdersFibreExactFourCenter

/-! Negative real affine paths represent the translated centered
characters. No periodicity is claimed for the individual split
coefficient paths on the covering integer line. -/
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

open Quant (Coeff)
open Agreement.Trans (term)
variable {p k : ℕ}

def path (U : Fin m → ZMod p) (a : ZMod p) (n : ℤ) : Vec m :=
  -(centered U a + (n:ℝ) • centered U 1)

lemma path_curve (U : Fin m → ZMod p) (a : ZMod p) : (flat m r).Curve (path U a) := by
  intro i
  let v := centered U 1 i
  let w := centered U a i
  have ht : curveGrading.deg 1 (fun n : ℤ => (n:ℝ)) :=
    ⟨_root_.Polynomial.X,by simp,by simp⟩
  have h := curveGrading.sub (curveGrading.const 0)
    (curveGrading.add (curveGrading.const w) (curveGrading.scale v ht))
  simpa only [path,Pi.neg_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    zero_sub,mul_comm v] using! h

lemma path_int [NeZero p] (U : Fin m → ZMod p) (a x : ZMod p) :
    integral (centered U (x+a) + path U a x.val) := by
  intro i
  have hz : ((center (U i*(x+a)) - (center (U i*a) + (x.val:ℝ)*center (U i*1)) : ℝ) :
      UnitAddCircle) = 0 := by
    rw [← nsmul_eq_mul,AddCircle.coe_sub,AddCircle.coe_add,AddCircle.coe_nsmul,
      center_circle,center_circle,center_circle,← map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val,
      mul_one,mul_add,map_add,add_comm,mul_comm x,sub_self]
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff 1).mp hz
  rw [zsmul_eq_mul,mul_one] at hn
  exact ⟨n,by simpa only [path,centered,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,
    smul_eq_mul,Int.cast_natCast,sub_eq_add_neg] using hn.symm⟩

lemma pull_curve {z : ℤ → Vec m} (hz : (flat m r).Curve z) (σ : Pick r m) :
    (base r).Curve (fun n => pull σ (z n)) := by
  intro i
  change curveGrading.deg 1 (fun n => (σ i).elim 0 (z n))
  cases σ i with
  | none => exact curveGrading.const (k:=1) 0
  | some j => exact hz j

lemma point_curve {z : ℤ → Vec r} (hz : (base r).Curve z)
    {c : ℤ → Coeff (base r)}
    (hc : ∀ a : Label r r, curveGrading.deg (r+1-grade (base r) a.val) (fun n => c n a.val)) :
    (M r).Curve (fun n => point (z n) (c n)) := by
  apply (Quant.raw (base r)).decode_curve (g := fun n => Quant.pack (base r) (z n) (c n))
  change ∀ i, curveGrading.deg (Quant.weight (base r) i)
    (fun n => Quant.pack (base r) (z n) (c n) i)
  apply Quant.keys
  rintro (j|a)
  · simp only [Quant.weight_key,Quant.wt,Quant.pack_left]
    exact hz j
  simp only [Quant.weight_key,Quant.wt,Quant.pack_right]
  exact hc a

def slice (a : Label r m) : Pick r m := (support a).choose
def localIndex (a : Label r m) : Label r r := (support a).choose_spec.choose

lemma local_weight (a : Label r m) :
    grade (base r) (localIndex a).val = grade (flat m r) a.val :=
  (support a).choose_spec.choose_spec.1

lemma local_mon (a : Label r m) (x : Vec m) :
    mon (localIndex a).val.val (pull (slice a) x) = mon a.val.val x :=
  (support a).choose_spec.choose_spec.2 x

def portion (J : Coeff (flat m r)) (z : Vec m) (a : Label r m) : Coeff (base r) :=
  term (localIndex a).val (delta J z a.val)

lemma portion_small (J : Coeff (flat m r)) (z : Vec m) (a : Label r m) :
    Quant.Small (base r) (portion J z a) := by
  intro b hb
  unfold portion term
  rw [if_neg (show b ≠ (localIndex a).val from fun he => hb (he.symm ▸ (localIndex a).property))]

lemma portion_curve {z : ℤ → Vec m} (hz : (flat m r).Curve z)
    (J : Coeff (flat m r)) (a : Label r m) :
    (M r).Curve (fun n => point (pull (slice a) (z n)) (portion J (z n) a)) := by
  apply point_curve (pull_curve hz (slice a))
  intro b
  by_cases h : b.val = (localIndex a).val
  · simp only [portion,term,h,local_weight]
    exact delta_degree J hz a
  simp only [portion,term,if_neg h]
  exact curveGrading.const _

lemma test_curve (U : Fin m → ZMod p) (a : ZMod p) (i : Fin m) :
    (M r).Curve (fun n => point (fun _ => path U a n i) 0) :=
  point_curve (z := fun n _ => path U a n i) (c := fun _ => 0)
    (fun _ => path_curve (r := r) U a i) (fun _ => curveGrading.const 0)

#print axioms portion_curve
#print axioms test_curve
end Mask
end Cyclic.Orders.Flag
end
