import OrdersNetworkFlagOperator
import OrdersBracketFlagDefs

/-! The kernel has unit mass. The first estimate applies to either
orientation of one shift and does not involve the height of the
density. Telescoping the coordinates then costs one term per axis. -/
noncomputable section
namespace Cyclic.Orders.Flag.Blur
open Finset Gowers NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

lemma log_estimate {a b R : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ R)
    (h : Real.log a - Real.log b ≤ R) : a - b ≤ R * (a+b) := by
  have hh := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at hh
  have h' : 1 - R ≤ b/a := by linarith
  have h'' := (le_div_iff₀ ha).mp h'
  nlinarith [mul_nonneg hr hb.le]

lemma log_abs {a b R : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ R)
    (h : |Real.log a - Real.log b| ≤ R) : |a-b| ≤ R * (a+b) := by
  apply abs_le.mpr
  constructor
  · have hh := log_estimate hb ha hr (by linarith [abs_le.mp h])
    linarith
  exact log_estimate ha hb hr (abs_le.mp h).2

variable {p d m n L : ℕ} [NeZero p] {U : Fin m → ZMod p} {w : ZMod p → ℝ}
  {δ : ℝ}

def tensor (w : ZMod p → ℝ) (x : X p d) : ℝ := ∏ i, w (x i)

lemma unit (hw : Kernel U n L w) : (𝔼 x : X p d, tensor w x) = 1 :=
  BoxSmooth.Valid.total (w := fun _ : Fin d => w) ⟨fun _ x => (hw.pos x).le,fun _ => hw.mean⟩

lemma nn (hw : Kernel U n L w) (x : X p d) : 0 ≤ tensor w x :=
  prod_nonneg fun _ _ => (hw.pos _).le

def variation (w : ZMod p → ℝ) (z : X p d) :=
  𝔼 x : X p d, |tensor w (x+z) - tensor w x|

lemma shifted_mean (hw : Kernel U n L w) (z : X p d) :
    (𝔼 x : X p d, tensor w (x+z)) = 1 := by
  rw [← unit (d:=d) hw]
  exact Fintype.expect_equiv (Equiv.addRight z) _ _ (fun _ => rfl)

lemma single_axis (hw : Kernel U n L w) (i : Fin d) (hδ : 0 ≤ δ)
    {t : ZMod p} (ht : Bohr U δ t) :
    variation w (Pi.single i t) ≤ 2 * ((2:ℝ)^L * δ) := by
  let z : X p d := Pi.single i t
  have h (x : X p d) :
      |tensor w (x+z) - tensor w x| ≤ 2^L*δ*(tensor w (x+z) + tensor w x) := by
    let b := ∏ j ∈ univ.erase i, w (x j)
    have hb : 0 ≤ b := prod_nonneg fun _ _ => (hw.pos _).le
    have h₁ : tensor w x = w (x i) * b := (mul_prod_erase _ _ (mem_univ i)).symm
    have h₂ : tensor w (x+z) = w (x i + t) * b := by
      rw [tensor,← mul_prod_erase _ _ (mem_univ i)]
      simp only [z,Pi.add_apply,Pi.single_eq_same]
      apply congrArg (w (x i+t) * ·)
      exact prod_congr rfl fun j hj => by rw [Pi.single_eq_of_ne (mem_erase.mp hj).1,add_zero]
    rw [h₁,h₂,← sub_mul,← add_mul,abs_mul,abs_of_nonneg hb,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (log_abs (hw.pos _) (hw.pos _) (by positivity) (hw.logLip hδ (x i) t ht)) hb
  unfold variation
  refine (expect_le_expect (s:=univ) (fun x _ => h x)).trans_eq ?_
  rw [← mul_expect,expect_add_distrib,shifted_mean hw,unit hw]
  ring

lemma variation_add (w : ZMod p → ℝ) (u v : X p d) :
    variation w (u+v) ≤ variation w u + variation w v := by
  have h : variation w u = 𝔼 x : X p d, |tensor w (x+v+u) - tensor w (x+v)| :=
    (Fintype.expect_equiv (Equiv.addRight v) _ _ (fun _ => rfl)).symm
  rw [h,variation,variation,← expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  rw [add_comm u v,← add_assoc]
  exact abs_sub_le _ _ _

lemma tensor_l1 (hw : Kernel U n L w) {z : X p d} (hδ : 0 ≤ δ)
    (hz : ∀ i, Bohr U δ (z i)) :
    variation w z ≤ (d:ℝ) * (2*((2:ℝ)^L*δ)) := by
  have aux (s : Finset (Fin d)) :
      variation w (∑ i ∈ s, Pi.single i (z i)) ≤ (s.card:ℝ) * (2*((2:ℝ)^L*δ)) := by
    induction s using Finset.induction_on with
    | empty => simp [variation]
    | @insert i s hi ih =>
      rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (variation_add _ _ _).trans ((add_le_add (single_axis hw i hδ (hz i)) ih).trans_eq
        (add_comm _ _))
  have he : ∑ i, Pi.single i (z i) = z := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  simpa only [he,card_univ,Fintype.card_fin] using aux univ

#print axioms single_axis
#print axioms tensor_l1
end Cyclic.Orders.Flag.Blur
end
