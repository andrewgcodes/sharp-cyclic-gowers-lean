import OrdersFibreNearFourEnergyTail
import OrdersFibreNearFourEnergyAverage

/-! An integral count below one vanishes. With log |G| bounded by
2^n, n+2 rounds of squaring are sufficient for all the characters. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset
open Sharp (eps)
open scoped Classical BigOperators Pointwise ComplexConjugate
set_option autoImplicit false
namespace Energy
open Cube (len len_pos len_nonneg len_mono)
open Fourier (power signal)
variable {G : Type} [AddCommGroup G] [Fintype G]
  {A B C D S T X Y : Finset (Fourier.Char G)}

variable {n : ℕ}

lemma card_limit (hG : Real.log (Fintype.card G) ≤ (2:ℝ)^n) (A : Finset (Fourier.Char G)) :
    len A * (1/2)^(2^(n+2):ℕ) ≤ 1 := by
  have ha : len A ≤ Fintype.card G := Nat.cast_le.mpr
    ((card_le_univ A).trans (AddChar.card_addChar_le G ℂ))
  rw [one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity), one_mul]
  apply ha.trans
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow,Nat.cast_pow,Nat.cast_ofNat,pow_add]
  have h₂ := Fourier.log_two (by norm_num : (2:ℝ) ≤ 2)
  nlinarith only [hG,mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℝ) ≤ 2^n),
    show 0 ≤ (2:ℝ)^n by positivity]

lemma threshold (hn : 2 ≤ n) : (3:ℝ)^(n+2)*eps (5*n) ≤ 1/4 := by
  rw [Sharp.eps,mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  have h : (3:ℝ)^(n+2) ≤ (2^2)^(n+2) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hs := mul_le_mul_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2^2)
  rw [← pow_mul,← pow_add] at hs
  exact (show (3:ℝ)^(n+2)*4 ≤ 2^(2*(n+2)+2) by norm_num at hs ⊢; exact hs).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))

lemma uniform (hn : 2 ≤ n) (hG : Real.log (Fintype.card G) ≤ (2:ℝ)^n)
    (hA : Optimal A) (w : G)
    (h : 4096 * len (far A w (eps (5*n))) ≤ len A) :
    ∀ x ∈ A, ‖x w - 1‖ ≤ 1/4 := by
  have hh := (iteration hA w (eps (5*n)) h (n+2)).trans (card_limit hG A)
  intro x hx
  apply le_trans _ (threshold hn)
  by_contra! he
  have hs : 1 ≤ len (far A w (3^(n+2)*eps (5*n))) := by
    unfold len
    exact_mod_cast (show 1 ≤ (far A w (3^(n+2)*eps (5*n))).card from
      card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,he⟩⟩)
  linarith

omit [Fintype G] in
lemma far_mono {Q : Fourier.Char G → Prop} {w : G} {t : ℝ}
    (h : ∀ z, Q z → ‖z w - 1‖ ≤ t) :
    far A w t ⊆ A.filter (fun y => ¬Q y) := by
  intro z hz
  obtain ⟨ha,hz'⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨ha,fun hv => hz'.not_ge (h z hv)⟩

variable {I : Type} [Fintype I]

theorem simultaneous (hn : 2 ≤ n) (hG : Real.log (Fintype.card G) ≤ (2:ℝ)^n)
    (hA : Optimal A) (p : Law I) (F : I → Prop) (B : I → G → Prop)
    (h : ∀ x ∈ A, miss p F (fun i y => ∀ w, B i w → ‖y w - 1‖ ≤ eps (5*n)) x ≤
      p.probability F / 8192) :
    ∃ F' : I → Prop, (∀ i, F' i → F i) ∧ p.probability F/2 ≤ p.probability F' ∧
      ∀ i, F' i → ∀ x ∈ A, ∀ y ∈ A, ∀ w, B i w → ‖(x-y) w - 1‖ ≤ 1/2 := by
  let R := fun (i : I) (y : Fourier.Char G) => ∀ w, B i w → ‖y w - 1‖ ≤ eps (5*n)
  obtain ⟨F',hf,hp,he⟩ := retain (R := R) hA.nonempty h
  refine ⟨F',hf,hp,?_⟩
  intro i hi x hx y hy w hw
  have ht : 4096 * len (far A w (eps (5*n))) ≤ len A := by
    apply le_trans _ (he i hi)
    refine mul_le_mul_of_nonneg_left (len_mono ?_) (by norm_num)
    exact far_mono (Q := R i) (fun _ hv => hv w hw)
  have hh := uniform hn hG hA w ht
  exact (disp_sub x y w).trans ((add_le_add (hh x hx) (hh y hy)).trans_eq (by norm_num))

#print axioms uniform
#print axioms simultaneous
end Energy
end Cyclic.Orders.NearFour
end
