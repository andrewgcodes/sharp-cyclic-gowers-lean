import OrdersControlReverseDefs
import OrdersCoordHierarchy
import OrdersGowersVariableDefs

/-! Starting the reverse induction with a single common list. The
variable choices stay fixed, including the sign at every vertex. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H : Type} [AddCommGroup H] {k j h a b L n d : ℕ}

variable {E : Params k H → Prop} {T : H → H → ℝ}

theorem ReverseStage.mono {M : ℕ} (hs : ReverseStage k h L T E) (hL : L ≤ M) :
    ReverseStage k h M T E := by
  obtain ⟨d,hd,P,hP,h⟩ := hs
  refine ⟨d,hd.trans hL,P,fun i => (hP i).mono hL,fun c hc => ?_⟩
  obtain ⟨z,hz,hz'⟩ := h c hc
  exact ⟨z,fun w i => (hz w i).trans (pow_le_pow_right₀ (by norm_num) hL),hz'⟩

lemma reverse_equation {P : Fin d → H → ℝ} {z : Word k → Fin d → ℤ}
    {f : H → ℝ} {c : Params k H}
    (h : alt (fun w => f (slot w c) + T (slot w c) (slot w c)) = 0)
    (hz : alt (fun w => f (slot w c)) =
      ∑ w, ∑ i, (z w i : ℝ) * P i (slot w c)) :
    ReverseEq P z (fun w => T (slot w c)) c := by
  rw [ReverseEq,sum_add_distrib,← hz]
  simpa only [alt,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
    mul_add,sum_add_distrib] using h

theorem reverse_start (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {H : Type} [AddCommGroup H] {L : ℕ}, 2 ≤ L →
      ∀ {f : H → ℝ} {T : H → H → ℝ} {E : Params k H → Prop}, NP (k-1) L f →
        (∀ c, E c → alt (fun w => f (slot w c) + T (slot w c) (slot w c)) = 0) →
        ReverseStage k (k-2) (L^C) T E := by
  obtain ⟨C,hC,h⟩ := NP.hierarchy (k-1) k (by omega) (by omega)
  refine ⟨C,hC,?_⟩
  intro H _ L hL f T E hf he
  obtain ⟨d,hd,P,hP,hz⟩ := h hL hf
  rw [show k-1-1 = k-2 by omega] at hP
  refine ⟨d,hd,P,hP,fun c hc => ?_⟩
  obtain ⟨z,hb,heq⟩ := hz c
  exact ⟨z,hb,reverse_equation (he c hc) heq⟩

theorem Layered.reverse_start (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {H : Type} [AddCommGroup H] {L j : ℕ}, 2 ≤ L →
      ∀ {A : H → Prop} {q : H → ℝ}, Layered k j L A q →
        ∃ (f : H → ℝ) (T : H → H → ℝ), NP (k-1) L f ∧ Choice j L T ∧
          (∀ x, A x → q x = f x + T x x) ∧
          ReverseStage k (k-2) (L^C) T (exactCube A q) := by
  obtain ⟨C,hC,h⟩ := Agreement.reverse_start k hk
  refine ⟨C,hC,?_⟩
  intro H _ L j hL A q hq
  obtain ⟨f,T,hf,hT,hq'⟩ := hq
  refine ⟨f,T,hf,hT,hq',h hL hf (fun c hc => ?_)⟩
  have he : (fun w => q (slot w c)) = fun w => f (slot w c) + T (slot w c) (slot w c) :=
    funext fun w => hq' _ (hc.1 w)
  rw [← he]
  exact hc.2

#print axioms reverse_start
#print axioms Layered.reverse_start
end Cyclic.Orders.Agreement
end
