import OrdersOrderedGlue
import OrdersOrderedLift
import OrdersOrderedDummy
noncomputable section
namespace Cyclic.Orders.Ordered
open Finset Sharp
open scoped Classical BigOperators
set_option autoImplicit false

variable {H V U W : Type} {m r n l j : ℕ}

open Cube
variable [AddCommGroup H] [Fintype H] [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V]

def transCost : ℕ → ℕ
  | 0 => 1
  | m+1 => glueCost m * (2*transCost m + 2)

theorem transCost_pos (m : ℕ) : 1 ≤ transCost m := by
  cases m with
  | zero => exact le_rfl
  | succ m => rw [transCost,glueCost]; exact Nat.mul_pos (by omega) (by omega)

theorem B.transpose {T : Tab m r H U} (hl : 1 ≤ l) (hT : B m r l T)
    (N : H → U →ₗ[ℚ] V) (Ω : (Fin m → H) → H → Prop)
    (G : Tab m (r+1) H V) (hg : ∀ p, Bottom (r+1) l (G p))
    (h : eps l ≤ pr (fun q : (Fin m → H) × H => Ω q.1 q.2 ∧
      ∀ x z, G q.1 x (Fin.cons q.2 z) = N q.2 (T q.1 x z))) :
    ∃ F : Tab m (r+1) H V, B m (r+1) (transCost m*l) F ∧
      eps (transCost m*l) ≤ pr (fun q : (Fin m → H) × H => Ω q.1 q.2 ∧
        ∀ x z, F q.1 x (Fin.cons q.2 z) = N q.2 (T q.1 x z)) := by
  induction m generalizing l with
  | zero =>
    rw [transCost,one_mul]
    exact ⟨G,B_zero.mpr (hg _),h⟩
  | succ m ih =>
    let j := (2*transCost m + 2)*l
    have hj : j = transCost m * (2*l) + 2*l := by unfold j; ring
    let S := fun t => eps (2*l) ≤ pr (Fits (Ordered.slice T t) N (Ordered.slice Ω t)
      (Ordered.slice G t))
    have hS : eps j ≤ pr S := by
      rw [← pr_cons_pair] at h
      have hu := prune_both hl h
      apply (eps_le (by omega : 2*l ≤ j)).trans
      unfold S Fits Ordered.slice
      exact hu
    have ha (t) : ∃ F : Tab m (r+1) H V, S t →
        B m (r+1) j F ∧ eps j ≤ pr (Fits (Ordered.slice T t) N (Ordered.slice Ω t) F) := by
      by_cases ht : S t
      · obtain ⟨F,hf,hw⟩ := ih (l := 2*l) (by omega) ((hT.slice t).mono (by omega))
          (Ordered.slice Ω t) (Ordered.slice G t) (fun p => (hg (Fin.cons t p)).mono (by omega)) ht
        exact ⟨F,fun _ => ⟨hf.mono (by omega),(eps_le (by omega : transCost m * (2*l) ≤ j)).trans hw⟩⟩
      · exact ⟨0,fun hs => (ht hs).elim⟩
    choose F hf using ha
    rw [transCost,mul_assoc]
    have hout := glue_fits (l := j) (by omega) (hT.mono (by omega)) N Ω S F hS
      (fun t ht => (hf t ht).1) (fun t ht => (hf t ht).2)
    unfold Fits at hout
    exact hout

end Cyclic.Orders.Ordered
end
