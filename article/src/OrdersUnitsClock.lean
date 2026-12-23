import OrdersUnitsJet

noncomputable section
namespace Cyclic.Orders.Nil.Units.Clock
open Period
open Interleaved (model read)
open scoped ContDiff
set_option autoImplicit false
variable {ι : Type} [Fintype ι] {d : ι → ℕ} (J : ∀ i, Model (d i))

abbrev Joined := Vec (Interleaved.dim (fun i => dim (J i)))

def restoreTime (z : Joined J) (t : ℝ) :=
  Interleaved.pack J fun i => atTime (J i) (read (parts J) z i) t

def restore (i₀ : ι) (z : Joined J) : Jet (model J) :=
  make (model J) (tick (J i₀) (read (parts J) z i₀)) (restoreTime J z)

lemma restore_read (x : Jet (model J)) (i : ι) :
    read (parts J) ((embed J).toFun x) i = split J i x :=
  Interleaved.read_pack (parts J) (fun j => split J j x) i

lemma restore_time (x : Jet (model J)) :
    restoreTime J ((embed J).toFun x) = atTime (model J) x := by
  funext t
  apply Interleaved.ext_read J
  intro i
  rw [restoreTime,Interleaved.read_pack,restore_read,split_time]

lemma restore_embed (i₀ : ι) (x : Jet (model J)) :
    restore J i₀ ((embed J).toFun x) = x := by
  rw [restore,restore_read,split_tick,restore_time]
  apply ext_ordered (model J)
  · rw [tick_make]
  exact time_make _ _ (value_lower (model J) _)

lemma restore_integral (i₀ : ι) (z : Joined J) (hz : integral z) :
    integral (restore J i₀ z) := by
  have hi := (Interleaved.integral_iff (parts J) z).mp hz
  apply integral_make (model J) (tick_int _ (hi i₀))
  intro n
  apply (Interleaved.integral_iff J _).mpr
  intro i
  rw [restoreTime,Interleaved.read_pack]
  exact atTime_int _ (hi i) n

lemma read_smooth (i : ι) :
    ContDiff ℝ ∞ (fun z : Joined J => read (parts J) z i) :=
  contDiff_pi.mpr (fun j => contDiff_apply ℝ ℝ (Interleaved.key (parts J) i j))

lemma restore_smooth (i₀ : ι) : ContDiff ℝ ∞ (restore J i₀) := by
  refine smooth_make (model J) (p := restoreTime J) ((smooth_tick _).comp (read_smooth J i₀)) ?_
  intro t
  apply contDiff_pi.mpr
  refine Interleaved.all_keys J ?_
  intro i j
  simp only [restoreTime,Interleaved.pack_key]
  exact contDiff_pi.mp ((smooth_at (J i) t).comp (read_smooth J i)) j

theorem retract (i₀ : ι) : Tri.Retraction (embed J) (restore J i₀) := by
  refine ⟨?_,restore_smooth J i₀,restore_embed J i₀,restore_integral J i₀⟩
  apply continuous_pi
  refine Interleaved.all_keys (parts J) ?_
  intro i j
  simp only [embed,Interleaved.pack_key]
  exact (continuous_apply j).comp (split_smooth J i).continuous

theorem lattice_iff (i₀ : ι) (x : Jet (model J)) : integral ((embed J).toFun x) ↔ integral x :=
  ⟨(retract J i₀).detects,(embed J).lattice x⟩

theorem linear_iff (i₀ : ι) (N : ℕ) (x : Jet (model J)) :
    (joint J).Linear N ((embed J).toFun x) ↔ (H (model J)).Linear N x := by
  rw [Model.Linear,Model.Linear,← (embed J).pow,lattice_iff J i₀]

theorem extend [Nonempty ι] (L : ℝ) (hL : 0 ≤ L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ F, (H (model J)).Decoder 1 L F →
      ∃ A, (joint J).Decoder 1 B A ∧ ∀ x, A ((embed J).toFun x) = F x := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨C,hC⟩ := (retract J i₀).inverse_lip
  refine ⟨Real.sqrt 2 * (L*C),by positivity,fun F hF => ?_⟩
  apply (joint J).extend_decoder (embed J).toFun F (by positivity) hF.1
  intro x y
  rw [mul_assoc]
  exact (hF.2 x y).trans (mul_le_mul_of_nonneg_left (hC x y) hL)

#print axioms linear_iff
#print axioms extend
end Cyclic.Orders.Nil.Units.Clock
end
