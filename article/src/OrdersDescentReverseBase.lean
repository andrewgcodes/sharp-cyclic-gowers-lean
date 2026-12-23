import OrdersControlReverseDefs
import OrdersCoordTrunc
import OrdersCoefficientsMetric

/-! The common integer rows on any collection of vertices cost at
most one bit per cube direction. At weight zero the common functions
are constants, so the entire cube already gives an integral box. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Denom.Exact Coefficients
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [AddCommGroup V] {k L n d : ℕ}

namespace UpperBox

lemma collect (P : Fin d → V) {z : Word k → Fin d → ℤ}
    (hz : ∀ w i, |z w i| ≤ (2:ℤ)^L) (s : Finset (Word k)) :
    IBox (L+k) P (∑ w ∈ s, ev P (z w)) := by
  refine ⟨∑ w ∈ s, z w,fun i => ?_,?_⟩
  · have hs : s.card ≤ 2^k := by
      simpa only [Fintype.card_finset,Fintype.card_fin] using card_le_univ s
    have hb : |(∑ w ∈ s, z w) i| ≤ (2:ℤ)^(L+k) := by
      rw [Finset.sum_apply]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun w _ => hz w i).trans ?_)
      rw [sum_const,nsmul_eq_mul,pow_add,mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (by positivity)
    rw [← Int.natCast_natAbs] at hb
    exact_mod_cast hb
  · simp only [ev,Finset.sum_apply,Finset.sum_smul]
    rw [sum_comm]

lemma neg {P : Fin d → V} {x : V} (h : IBox L P x) : IBox L P (-x) := by
  obtain ⟨z,hz,rfl⟩ := h
  exact ⟨-z,fun i => by simpa using hz i,by simp [ev]⟩

lemma scalar {T : H → H → ℝ} {P : Fin d → H → ℝ} (hP : ∀ i, NP 0 L (P i))
    {c : Params k H} (h : ReverseHit k L P T c) :
    IBox (L+k) (fun i => P i 0) (alt (fun w => T (slot w c) (slot w c))) := by
  obtain ⟨z,hz,he⟩ := h
  have heq : (∑ w, ev (fun i => P i 0) (z w)) +
      alt (fun w => T (slot w c) (slot w c)) = 0 := by
    rw [ReverseEq,sum_add_distrib] at he
    simpa only [ev,alt,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
      fun i x => (hP i).zero_const x] using he
  rw [eq_neg_of_add_eq_zero_right heq]
  exact neg (collect _ hz univ)

end UpperBox

theorem reverse_event_zero [Fintype H] {T : H → H → ℝ}
    {A : H → Prop} {E : Params k H → Prop} (hE : eps n ≤ Cube.pr E)
    (ha : ∀ c, E c → inside A c) (hr : ReverseStage k 0 L T E) :
    ∃ d ≤ L, ∃ P : Fin d → ℝ, eps n ≤ Cube.pr (event (k:=k) A (fun x => T x x) (IBox (L+k) P)) := by
  obtain ⟨d,hd,P,hP,hit⟩ := hr
  exact ⟨d,hd,fun i => P i 0,hE.trans (Cube.pr_mono fun c hc =>
    ⟨ha c hc,UpperBox.scalar hP (hit c hc)⟩)⟩

#print axioms reverse_event_zero
end Cyclic.Orders.Agreement
end
