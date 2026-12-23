import OrdersDriftBundle

/-! An additive error may have a short vector representative.
Uniqueness is only required modulo a vector subspace, on which
the readout vanishes. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rectify
open Finset
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
  {π : E →+ G} {L R : ℝ} {M : ℕ}

structure Long (π : E →+ G) (L : ℝ) where
  W : Submodule ℝ E
  kill : ∀ x ∈ W, π x = 0
  short : ∀ x, ‖x‖ ≤ L → π x = 0 → x ∈ W

omit [NormedSpace ℝ E] in
lemma sub {a b : G} {T : ℝ} (ha : Close π R a) (hb : Close π T b) :
    Close π (R+T) (a-b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

lemma from_gap {r : ℕ} {U : NearFour.Vec r} {W : Submodule ℝ (NearFour.Vec r)}
    (h : NearFour.Slope.Gap U W L) : Nonempty (Long (Drift.step U W) L) :=
  ⟨⟨W,fun _ hx => Drift.step_zero h hx,fun _ => Drift.near_zero h⟩⟩

theorem division (h : Long π L) (hr : 3*R ≤ L)
    (g : G) (hM : 1 ≤ M) (hs : ∀ n : ℕ, n ≤ M → Close π R (n • g)) :
    Close π (R/M) g := by
  unfold Close at hs
  choose z hz he using hs
  let a := z 1 hM
  have ha : π a = g := (he 1 hM).trans (one_smul ..)
  have hd (n) (hn : n ≤ M) : z n hn - n • a ∈ h.W := by
    induction n with
    | zero =>
      rw [zero_smul,sub_zero]
      exact h.short _ (by linarith [hz 0 hn,norm_nonneg (z 0 hn)]) (by rw [he,zero_smul])
    | succ n ih =>
      have h' := Nat.le_of_succ_le hn
      have hm : z (n+1) hn - (z n h'+a) ∈ h.W := by
        apply h.short
        · apply (norm_sub_le _ _).trans
          linarith [norm_add_le (z n h') a,hz n h',hz (n+1) hn,show ‖a‖ ≤ R from hz _ _]
        rw [map_sub,map_add,he,he,ha,succ_nsmul,sub_self]
      rw [succ_nsmul]
      convert h.W.add_mem hm (ih h') using 1
      abel
  have hp : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
  refine ⟨(M:ℝ)⁻¹ • z M le_rfl,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hz M le_rfl) (by positivity)
  have e := h.W.smul_mem (M:ℝ)⁻¹ (hd M le_rfl)
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_sub,inv_smul_smul₀ hp.ne'] at e
  exact (sub_eq_zero.mp ((map_sub _ _ _).symm.trans (h.kill _ e))).trans ha

#print axioms division
end Cyclic.Orders.Joint.Rectify
end
