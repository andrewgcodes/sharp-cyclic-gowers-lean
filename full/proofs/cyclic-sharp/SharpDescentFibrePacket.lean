import SharpDescentFibreEnvelope
import SharpCoordDualChar

/-! Inversion in a single discrete fibre. The transform is bounded by one
uniformly in the frequency, including at noncanonical dual points. -/
noncomputable section
namespace Cyclic.Sharp.Fibre
open MeasureTheory
open scoped Classical Matrix ComplexConjugate
set_option autoImplicit false

variable {d m t : ℕ} {M : Mat d m} {H : Torus t → Ext M → ℂ}

def barred (H : Torus t → Ext M → ℂ) (z : Torus t) (x : Ext M) := conj (H z x)

lemma Data.barred (h : Data H) : Data (barred H) := by
  refine ⟨Complex.continuous_conj.measurable.comp h.meas,?_,?_⟩
  · intro z a; simpa only [Fibre.barred,Complex.norm_conj] using h.sum z a
  · intro z a; simpa only [Fibre.barred,Complex.norm_conj] using h.bound z a

def freq (M : Mat d m) (θ : Torus m) : Ext.Dual M := Ext.mk Mᵀ θ 0

lemma freq_meas (M : Mat d m) : Measurable (freq M) :=
  Ext.mk_meas measurable_id measurable_const

def packet (H : Torus t → Ext M → ℂ) (z : Torus t) (ξ : Ext.Dual M) (a : Torus d) :=
  ∑' l, H z (Ext.mk M a l) * Ext.char ξ (Ext.mk M a l)

lemma Data.packet_bound (h : Data H) (z : Torus t) (ξ : Ext.Dual M) (a : Torus d) :
    ‖packet H z ξ a‖ ≤ 1 := by
  have he : (fun l => ‖H z (Ext.mk M a l) * Ext.char ξ (Ext.mk M a l)‖) =
      fun l => ‖H z (Ext.mk M a l)‖ := by
    funext i; rw [norm_mul,Ext.norm_char,mul_one]
  have hs : Summable (fun l => ‖H z (Ext.mk M a l) * Ext.char ξ (Ext.mk M a l)‖) := by
    rw [he]; exact h.sum z a
  exact (norm_tsum_le_tsum_norm hs).trans (by rw [he]; exact h.bound z a)

lemma Data.packet_meas (h : Data H) {X : Type} [MeasurableSpace X]
    {z : X → Torus t} {ξ : X → Ext.Dual M} {a : X → Torus d} (hz : Measurable z)
    (hξ : Measurable ξ) (ha : Measurable a) : Measurable (fun x => packet H (z x) (ξ x) (a x)) := by
  unfold packet
  apply Measurable.tsum (f := fun l x => H (z x) (Ext.mk M (a x) l) *
    Ext.char (ξ x) (Ext.mk M (a x) l))
  intro l
  have hx : Measurable (fun x => Ext.mk M (a x) l) := Ext.mk_meas ha measurable_const
  exact (h.eval hz hx).mul ((Ext.measurable_char M).comp
    (f := fun x => (ξ x,Ext.mk M (a x) l)) (hξ.prodMk hx))

def probe (H : Torus t → Ext M → ℂ) (z : Torus t) (x : Ext M) (θ : Torus m) :=
  packet H z (freq M θ) x.base * Ext.char (freq M θ) (-x)

lemma Data.probe_meas (h : Data H) (z : Torus t) (x : Ext M) :
    Measurable (probe H z x) :=
  (h.packet_meas measurable_const (freq_meas M) measurable_const).mul
    ((Ext.measurable_char_left (-x)).comp (freq_meas M))

lemma Data.probe_bound (h : Data H) (z : Torus t) (x : Ext M) (θ : Torus m) :
    ‖probe H z x θ‖ ≤ 1 := by
  rw [probe,norm_mul,Ext.norm_char,mul_one]
  exact h.packet_bound _ _ _

theorem Data.inversion (h : Data H) (z : Torus t) (x : Ext M) :
    (∫ θ, probe H z x θ ∂haar m) = H z x := by
  let pt := fun l => Ext.mk M x.base l
  let f := fun l θ => H z (pt l) * Ext.char (freq M θ) (pt l - x)
  have he (θ : Torus m) : probe H z x θ = ∑' l, f l θ := by
    rw [probe,packet,← tsum_mul_right]
    apply tsum_congr
    intro l
    simp only [f,pt,sub_eq_add_neg,Ext.char_add,mul_assoc]
  have hm (l : Z m) : Measurable (f l) :=
    measurable_const.mul ((Ext.measurable_char_left _).comp (freq_meas M))
  have hn (l : Z m) (θ : Torus m) : ‖f l θ‖ = ‖H z (pt l)‖ := by
    simp only [f,norm_mul,Ext.norm_char,mul_one]
  have hi (l : Z m) : Integrable (f l) (haar m) :=
    Integrable.of_bound (hm l).aestronglyMeasurable _
      (Filter.Eventually.of_forall (fun θ => (hn l θ).le))
  have hs : Summable (fun l => ∫ θ, ‖f l θ‖ ∂haar m) := by
    simpa [hn,pt] using h.sum z x.base
  have ho (l : Z m) : (∫ θ, f l θ ∂haar m) = if l = x.label then H z x else 0 := by
    have hb : (pt l - x).base = 0 := by
      simp only [sub_eq_add_neg,Ext.add_base,Ext.neg_base,pt,Ext.mk_base,add_neg_cancel]
    rw [show f l = fun θ => H z (pt l) * Ext.char (Ext.mk Mᵀ θ 0) (pt l - x) from rfl,
      integral_const_mul,Ext.integral_char_base hb]
    by_cases hl : l = x.label
    · subst l; simp [pt]
    · have hn : pt l - x ≠ 0 := fun e => hl (congrArg Ext.label (sub_eq_zero.mp e))
      simp [hl,hn]
  simp only [he,← integral_tsum_of_summable_integral_norm hi hs,ho]
  rw [tsum_eq_single x.label (fun l hl => if_neg hl),if_pos rfl]

#print axioms Data.inversion
#print axioms Data.packet_bound

end Cyclic.Sharp.Fibre
