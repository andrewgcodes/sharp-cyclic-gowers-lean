import OrdersLowerNearFourWordDefs
import ShortIndividualMetric
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A signed spanning subset of a character set can have at most
logarithmically many elements. A narrower arc on just those characters
therefore controls every character of the original set. -/
noncomputable section
namespace Cyclic.Orders.NearFour.WordProof
open Finset Fourier
open Sharp (eps)
open scoped Classical Pointwise ComplexConjugate
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] [Fintype G] {n a : ℕ}

lemma subadd (x y : Fourier.Char G) (w : G) :
    ‖(x+y) w - 1‖ ≤ ‖x w - 1‖ + ‖y w - 1‖ := by
  rw [AddChar.add_apply,show x w * y w - 1 = (x w-1)*y w + (y w-1) by ring]
  simpa only [norm_mul,AddChar.norm_apply,mul_one] using norm_add_le ((x w-1)*y w) (y w-1)

lemma signed_sum (T : Finset (Fourier.Char G)) {δ : ℝ} (w : G)
    (h : ∀ x ∈ T, ‖x w - 1‖ ≤ δ) :
    ‖Balls.total T w - 1‖ ≤ (T.card:ℝ)*δ := by
  induction T using Finset.induction_on with
  | empty => simp [Balls.total]
  | @insert x T hx ih =>
    rw [Balls.total,sum_insert hx,card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      add_comm ((T.card:ℝ)*δ)]
    exact (subadd _ _ w).trans (add_le_add (h _ (mem_insert_self ..))
      (ih (fun y hy => h _ (mem_insert_of_mem hy))))

lemma signed_diff {T U V : Finset (Fourier.Char G)} {δ : ℝ} (hd : 0 ≤ δ)
    (hu : U ⊆ T) (hv : V ⊆ T) (w : G) (h : ∀ x ∈ T, ‖x w - 1‖ ≤ δ) :
    ‖(Balls.total U - Balls.total V) w - 1‖ ≤ 2 * T.card * δ := by
  have hb (X : Finset (Fourier.Char G)) (hx : X ⊆ T) :
      ‖Balls.total X w - 1‖ ≤ (T.card:ℝ)*δ :=
    (signed_sum X w (fun x hi => h x (hx hi))).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hx)) hd)
  rw [sub_eq_add_neg (Balls.total U),mul_assoc,two_mul]
  refine (subadd _ _ w).trans (add_le_add (hb _ hu) ?_)
  rw [AddChar.neg_apply,AddChar.map_neg_eq_conj,← map_one (starRingEnd ℂ),← map_sub,
    Complex.norm_conj]
  exact hb _ hv

lemma short_length (hn : 2 ≤ n) (hg : Real.log (Fintype.card G) ≤ (2:ℝ)^n)
    {T : Finset (Fourier.Char G)}
    (hd : (Short.Individual.exactBalls _).dissociated T 0) : T.card ≤ 2^(2*n) := by
  have h : T.powerset.card ≤ (univ : Finset (Fourier.Char G)).card := by
    refine card_le_card_of_injOn Balls.total (fun _ _ => mem_univ _) ?_
    intro x hx y hy he
    exact hd x hx y hy (sub_eq_zero.mpr he)
  rw [card_powerset,card_univ,AddChar.card_eq] at h
  have hl := (Real.log_le_log (by positivity : (0:ℝ) < 2^T.card) (by exact_mod_cast h :
    (2:ℝ)^T.card ≤ Fintype.card G)).trans hg
  rw [Real.log_pow] at hl
  have hh : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2 : (2:ℝ) ≤ 2^n := le_self_pow₀ (by norm_num) (by omega)
  have hbound : (T.card:ℝ) ≤ (2:ℝ)^(2*n) := by
    rw [two_mul,pow_add]
    nlinarith only [hl,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg T.card),
      mul_le_mul_of_nonneg_right h2 (show (0:ℝ) ≤ 2^n by positivity)]
  exact_mod_cast hbound

theorem short_set (hn : 2 ≤ n) (hg : Real.log (Fintype.card G) ≤ (2:ℝ)^n)
    (S : Finset (Fourier.Char G)) (a : ℕ) :
    ∃ T ⊆ S, T.card ≤ 2^(2*n) ∧ ∀ w : G,
      (∀ x ∈ T, ‖x w - 1‖ ≤ eps ((a+3)*n)) → ∀ x ∈ S, ‖x w - 1‖ ≤ eps (a*n) := by
  obtain ⟨T,hT,ht,hspan⟩ := (Short.Individual.exactBalls _).greedy 0 (S : Set (Fourier.Char G))
    (2^(2*n)+1) (fun T _ hs hd => by have := short_length hn hg hd; omega)
  have hc : T.card ≤ 2^(2*n) := Nat.le_of_lt_succ ht
  refine ⟨T,hT,hc,?_⟩
  intro w hw x hx
  obtain ⟨U,hu,V,hv,he⟩ := hspan x hx
  rw [show x = Balls.total U - Balls.total V from sub_eq_zero.mp he]
  apply (signed_diff (by unfold eps; positivity) hu hv w hw).trans
  have hb : 2 * (T.card:ℝ) ≤ (2:ℝ)^(3*n) := by
    rw [show 3*n = n+2*n by omega,pow_add]
    exact mul_le_mul (le_self_pow₀ (by norm_num) (by omega)) (by exact_mod_cast hc)
      (Nat.cast_nonneg _) (by positivity)
  apply (mul_le_mul_of_nonneg_right hb (by unfold eps; positivity : 0 ≤ eps ((a+3)*n))).trans_eq
  rw [eps,eps,add_mul,pow_add,← div_div]
  exact mul_div_cancel₀ _ (by positivity)

#print axioms short_set
end Cyclic.Orders.NearFour.WordProof
end
