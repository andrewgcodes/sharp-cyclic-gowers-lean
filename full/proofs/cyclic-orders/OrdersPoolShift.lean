import OrdersResponseNoise

/-! If adding Z to Y costs little entropy, typical translates
of Y by Z are close to the law of their sum. -/
noncomputable section
namespace Cyclic.Orders.Joint.Pool
open Finset
open NearFour (convPow pinsker)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] [Fintype G]

def variation (P : Law G) (v : G) := ∑ x, |P.mass (x+v) - P.mass x|

def shifted (Y : Law G) (z : G) := Y.map (fun x => x+z)

def dev (Y R : Law G) (z : G) :=
  ∑ x, |(shifted Y z).mass x - R.mass x|

lemma dev_nonneg (Y R : Law G) (z : G) : 0 ≤ dev Y R z :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem dev_bound (Y Z : Law G) :
    Z.avg (dev Y (Y.conv Z)) ^ 2 ≤ 4 * Y.cost Z := by
  let K := shifted Y
  have hr : Y.conv Z = Z.bind K := by
    apply Law.avg_ext
    intro f
    simp only [Law.avg_conv,Law.avg_bind,K,shifted,Law.avg_map]
    exact Law.avg_swap _ _ _
  have he : Z.IC K = Y.cost Z := by
    have hk (z) : (K z).H = Y.H := Law.H_map_inj Y _ (add_left_injective _)
    rw [Law.IC,Law.cost,hr]
    simp only [hk,Law.avg_const]
  rw [← he,Law.IC_KL,hr]
  refine (Z.avg_sq _).trans ?_
  rw [← Law.avg_smul]
  refine Law.avg_mono _ fun z hz => pinsker ?_
  exact fun x hx => (Z.bind_support K _).mpr ⟨z,hz,hx⟩

lemma dev_pair (Y R : Law G) (z v : G) :
    variation Y v ≤ dev Y R z + dev Y R (z+v) := by
  have h (a x : G) : (shifted Y a).mass (x+a) = Y.mass x := by
    simp [shifted,Law.mass_map]
  unfold dev variation
  rw [← sum_add_distrib,← Equiv.sum_comp (Equiv.addRight (z+v))
    (fun y => |(shifted Y z).mass y-R.mass y| + |(shifted Y (z+v)).mass y-R.mass y|)]
  apply sum_le_sum
  intro x _
  change _ ≤ |(shifted Y z).mass (x+(z+v))-R.mass _| +
    |(shifted Y (z+v)).mass (x+(z+v))-R.mass _|
  rw [h,show (shifted Y z).mass (x+(z+v)) = Y.mass (x+v) by
    rw [show x+(z+v)=x+v+z by abel,h],abs_sub_comm (Y.mass x) (R.mass _)]
  exact abs_sub_le _ _ _

#print axioms dev_bound
#print axioms dev_pair
end Cyclic.Orders.Joint.Pool
end
