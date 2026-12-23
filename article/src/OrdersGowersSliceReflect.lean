import OrdersGowersSlicePhase
import SharpNetworkGCSReflect

/-! A direction can be sampled by first fixing the other coordinates,
then sampling the second base independently on the torus. -/
noncomputable section
namespace Cyclic.Orders.Nil.Slice
open Sharp MeasureTheory Filter Finset
open scoped Classical BigOperators ComplexConjugate ENNReal
set_option autoImplicit false
variable {r a k : ℕ} {M : Twist.IMat r} {B : Vec r → Vec r → ℝ}
  {θ : Z r → ℂ} {F : Vertex a → Vec r → ℂ} {f : Vec r → ℂ}

open Sharp.Twist.Reflection (part part_measurable part_bound part_integrable fill fill_preserving
  filled split_last innerMean inner_integrable cs)

variable {F : Vertex (k+1) → Vec r → ℂ}
def faceMean (i : Fin (k+1)) (F : Vertex (k+1) → Vec r → ℂ) (h : Fin k → Torus r) :=
  ∫ x, Gowers.face i F (fun j => Ext.rep (fill i 0 h j)) (Ext.rep x) ∂haar r

lemma face_memLp (hF : ∀ w, Twist.Conditions M B θ (F w)) (i : Fin (k+1)) :
    MemLp (faceMean i F) (ENNReal.ofReal 2) (steps k r) := by
  let S := ((univ : Vertex (k+1)).erase i).powerset
  have hg : Measurable (fill i (0:Torus r)) :=
    (fill_preserving _).measurable.comp (measurable_const.prodMk measurable_id)
  have he : Measurable (Function.uncurry
      (fun (h : Fin k → Torus r) (x : Torus r) => part S F (fill i 0 h) x)) :=
    part_measurable (fun w => (hF w).measurable) S (hg.comp measurable_fst) measurable_snd
  have ha : StronglyMeasurable (faceMean i F) := he.stronglyMeasurable.integral_prod_right
  obtain ⟨C,hC⟩ := part_bound (fun w => (hF w).bounded) S
  refine MemLp.of_bound ha.aestronglyMeasurable C (Eventually.of_forall fun h => ?_)
  have hh := norm_integral_le_of_norm_le_const (μ := haar r)
    (f := fun x => part S F (fill i 0 h) x) (Eventually.of_forall (hC _))
  rw [probReal_univ,mul_one] at hh
  exact hh

lemma decouple (hk : 2 ≤ k) (hF : ∀ w, Twist.Conditions M B θ (F w))
    (i : Fin (k+1)) (u : Fin k → Torus r) :
    (∫ t, innerMean F (fill i t u) ∂haar r) =
      faceMean i F u * conj (faceMean i (fun w => F (insert i w)) u) := by
  let v := fun j => Ext.rep (fill i 0 u j)
  let P := Gowers.face i F v
  let Q := Gowers.face i (fun w => F (insert i w)) v
  have hg : Measurable (fun z : Torus r × Torus r => fill i z.1 u) :=
    (fill_preserving _).measurable.comp (measurable_fst.prodMk measurable_const)
  have hi : Integrable (Function.uncurry (fun (t x : Torus r) =>
      Gowers.cube F (fun j => Ext.rep (fill i t u j)) (Ext.rep x)))
      ((haar r).prod (haar r)) :=
    part_integrable (fun w => (hF w).measurable) (fun w => (hF w).bounded) _ hg measurable_snd
  have hp : Twist.Periodic Q :=
    face_periodic (F := fun w => F (insert i w)) (by omega) (fun w => hF _) i v
  have he (x t : Torus r) :
      Gowers.cube F (fun j => Ext.rep (fill i t u j)) (Ext.rep x) =
        P (Ext.rep x) * conj (Q (Ext.rep (x+t))) := by
    rw [filled,Gowers.cube_split,← hp.add x t]
  unfold innerMean
  rw [integral_integral_swap hi]
  simp only [he,integral_const_mul,integral_conj]
  have ht (x : Torus r) : (∫ t, Q (Ext.rep (x+t)) ∂haar r) =
      ∫ t, Q (Ext.rep t) ∂haar r :=
    integral_add_left_eq_self (fun t => Q (Ext.rep t)) x
  simp only [ht,integral_mul_const]
  rfl

theorem mix_split (hk : 2 ≤ k) (hF : ∀ w, Twist.Conditions M B θ (F w))
    (i : Fin (k+1)) :
    mix (k+1) F =
      ∫ u, faceMean i F u * conj (faceMean i (fun w => F (insert i w)) u) ∂steps k r := by
  have hi := inner_integrable (fun w => (hF w).measurable) (fun w => (hF w).bounded)
  exact (split_last i _ hi).trans (integral_congr_ae (Eventually.of_forall (decouple hk hF i)))

lemma mix_reflected (hk : 2 ≤ k) (hF : ∀ w, Twist.Conditions M B θ (F w))
    (i : Fin (k+1)) (hc : Gowers.face i (fun w => F (insert i w)) = Gowers.face i F) :
    ‖mix (k+1) F‖ = ∫ u, ‖faceMean i F u‖^2 ∂steps k r := by
  have he : faceMean i (fun w => F (insert i w)) = faceMean i F := by
    funext u; unfold faceMean; rw [hc]
  rw [mix_split hk hF i,he]
  simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,integral_complex_ofReal,Complex.norm_real]
  exact Real.norm_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))

theorem reflect (hk : 2 ≤ k) (hF : ∀ w, Twist.Conditions M B θ (F w)) (i : Fin (k+1)) :
    ‖mix (k+1) F‖^2 ≤ ‖mix (k+1) (fun w => F (w.erase i))‖ *
      ‖mix (k+1) (fun w => F (insert i w))‖ := by
  rw [mix_split hk hF i,
    mix_reflected hk (F := fun w => F (w.erase i)) (fun w => hF _) i
      ((Gowers.face_erase_insert i F).trans (Gowers.face_erase i F).symm),
    mix_reflected hk (F := fun w => F (insert i w)) (fun w => hF _) i (by simp only [insert_idem])]
  have he : faceMean i (fun w => F (w.erase i)) = faceMean i F := by
    funext u; unfold faceMean; rw [Gowers.face_erase]
  rw [he]
  exact cs (face_memLp hF i) (face_memLp (F := fun w => F (insert i w)) (fun w => hF _) i)

#print axioms mix_split
#print axioms reflect

end Cyclic.Orders.Nil.Slice
end
