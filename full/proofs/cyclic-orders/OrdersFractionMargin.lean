import OrdersFractionRetain

/-! Keep a strict margin for eight-term comparisons.
A common interval of length one ten-thousandth keeps the
sum over the translated mixed differences small. -/
noncomputable section
namespace Cyclic.Orders.Joint.Fraction
open Finset Module
open NearFour (Vec Lifts Freiman Separate BiAffine)
open NearFour.Exact
open NearFour.Exact.Periods (dot Frame)
open NearFour.Exact.KernelGrid (cast cast_integral cast_surj)
open Sharp (eps)
open Coord (integral)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d r s p l n m B A t : ℕ} {U : Vec d}
open NearFour.Exact.Pivot (axis row eval_expansion combine eval_combine)
variable {D : ZMod p × ZMod p → Prop}
    {Z : ZMod p → Vec r} {Y : ZMod p → Vec s} {f : ZMod p → ZMod p → Vec d}


def side (x : ℝ) : Fin (2^12) :=
  ⟨min 4095 ⌊10000 * (x+1/8)⌋₊,by
    exact lt_of_le_of_lt (min_le_left _ _) (by decide : 4095 < 2^12)⟩

def off (j : Fin (2^12)) : ℝ := ((j.val : ℝ) + 1/2)/10000 - 1/8

lemma margin {x : ℝ} (hx : |x| ≤ 1/8) : |x - off (side x)| ≤ 1/20000 := by
  rw [abs_le] at hx ⊢
  have h₀ : 0 ≤ 10000 * (x+1/8) := by linarith only [hx]
  have h₁ := Nat.floor_le h₀
  have h₂ := Nat.lt_floor_add_one (10000 * (x+1/8))
  have h₃ : ⌊10000 * (x+1/8)⌋₊ ≤ 4095 := by
    exact_mod_cast (show (⌊10000 * (x+1/8)⌋₊ : ℝ) ≤ 4095 by linarith only [hx,h₁])
  simp only [off,side,min_eq_right h₃]
  constructor <;> linarith only [h₁,h₂]

theorem narrow_margin [NeZero p] (hp : eps n ≤ pr D) (hf : Separate D f) :
    ∃ T : ZMod p × ZMod p → Prop, (∀ z, T z → D z) ∧ eps (n+14*d) ≤ pr T ∧
      ∃ c : Vec d, (∀ x y, T (x,y) → ∀ i, |angles f c x y i| ≤ 1/20000) ∧
        Separate T (floors f) ∧ Separate T (angles f c) := by
  obtain ⟨S,hs,hm,c,hc,hw,_⟩ := narrow hp hf
  let e := Fintype.equivFinOfCardEq (show Fintype.card (Fin d → Fin (2^12)) = 2^(12*d) by rw [pow_mul];simp)
  let g (z : ZMod p × ZMod p) := fun i => side (angles f c z.1 z.2 i)
  obtain ⟨j,hj⟩ := Ordered.freeze_tag (j:=12*d) (fun z => e (g z)) hm
  let T := fun z => e (g z) = j ∧ S z
  have ht : ∀ z, T z → S z := fun _ h => h.2
  have hw' := restrict_pair hw ht
  have hf' := restrict_pair hf (fun z h => hs z (ht z h))
  let c' : Vec d := fun i => c i + off (e.symm j i)
  refine ⟨T,fun z h => hs z (ht z h),by rw [show n+14*d=n+2*d+12*d by omega]; exact hj,c',?_,hw',?_,?_⟩
  · intro x y h i
    have he : side (angles f c x y i) = e.symm j i := by rw [← h.1,Equiv.symm_apply_apply]
    have hb := margin (hc x y h.2 i)
    rw [he] at hb
    simpa only [c',angles,← sub_sub] using hb
  · exact fun x => angle_law (c:=c') (hf'.1 x) (hw'.1 x)
  · exact fun y => angle_law (c:=c') (hf'.2 y) (hw'.2 y)

#print axioms margin
#print axioms narrow_margin

end Cyclic.Orders.Joint.Fraction
end
