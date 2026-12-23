import OrdersWeylGridCarry

/-! A biased product test controls a bilinear form in two small slots.
Changing the desired tolerance only costs resolution in the first slot. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.WeylGrid
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

open Test (vec)

variable {a n L p m r I J : ℕ} [NeZero p] {γ : Fin m → ZMod p} {χ : Fin r → ZMod p}
    {w : ZMod p → ℝ} {t u : ZMod p} {ρ σ ζ : ℝ}

lemma spare (hn : a + 5 ≤ n) : eps (a+1) + 4 * eps n < eps a := by
  apply lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left (smaller hn)
    (by norm_num : (0:ℝ) ≤ 4)))
  rw [eps,eps,eps,pow_add,pow_add]
  field_simp
  norm_num

lemma second_cost (a : ℕ) : 2 / ((2^(2*a+4):ℕ):ℝ) ≤ eps (a+1)^2 := by
  rw [Nat.cast_pow,Nat.cast_ofNat,eps,div_pow,one_pow,← pow_mul,
    show (a+1)*2 = 2*a+2 by omega,pow_add,pow_add]
  field_simp
  norm_num

lemma bias_pair (γ : Fin m → ZMod p) (w : ZMod p → ℝ) (A : Bil m) (c d : ZMod p → ℂ) :
    pair w (integrand γ A c d) =
     𝔼 x, 𝔼 y, (w x:ℂ) * (w y:ℂ) * c x * d y * e (A (vec γ x) (vec γ y)) := by
  simp only [pair,avg,mul_expect,integrand,mul_assoc]

theorem inverse [NeZero I] [NeZero J]
    (hw : Kernel (Fin.append γ χ) n L w) (hn : a+5 ≤ n) (hL : 2 ≤ L)
    (A : Bil m) (c d : ZMod p → ℂ) (hc : ∀ x, ‖c x‖ ≤ 1) (hd : ∀ y, ‖d y‖ ≤ 1)
    (hb : eps a ≤ ‖𝔼 x, 𝔼 y, (w x:ℂ) * (w y:ℂ) * c x * d y *
      e (A (vec γ x) (vec γ y))‖)
    (hJ : 2/(J:ℝ) ≤ eps (a+1)^2) (hζ : 0 < ζ) (hIJ : (J:ℝ) ≤ I*ζ)
    (hρ : (I:ℝ)*ρ ≤ eps L) (hσ : (J:ℝ)*σ ≤ eps L)
    (ht : Bohr (Fin.append γ χ) ρ t) (hu : Bohr (Fin.append γ χ) σ u) :
    Near J ζ (A (vec γ t) (vec γ u)) := by
  by_contra hfar
  have hε : 0 ≤ eps (a+1) := by unfold eps; positivity
  have hh := grid_compare hw (integrand_unit γ A c d hc hd)
    (shift_small hL ht hρ) (shift_small hL hu hσ) hε (fun x y hx hy =>
      le_of_sq_le_sq ((translated_bound hL (by omega : 3 ≤ n) A c d hc hd ht hu
        hρ hσ hζ hIJ hfar hx hy).trans hJ) hε)
  rw [bias_pair] at hh
  exact (spare hn).not_ge (hb.trans hh)

lemma scale_bits (L b : ℕ) : ((2^b:ℕ):ℝ) * eps (L+b) = eps L := by
  rw [Nat.cast_pow,Nat.cast_ofNat,eps,eps,pow_add]
  field_simp

lemma choose_length (J : ℕ) [NeZero J] (hζ : 0 < ζ) (hz : ζ ≤ 1) :
    ∃ I : ℕ, 0 < I ∧ (J:ℝ) ≤ I*ζ ∧ (I:ℝ)*ζ ≤ 2*J := by
  let I := ⌈(J:ℝ)/ζ⌉₊
  have hJ : (1:ℝ) ≤ J := by exact_mod_cast NeZero.pos J
  have h : (J:ℝ) ≤ I*ζ := (div_le_iff₀ hζ).mp (Nat.le_ceil _)
  have hh : (I:ℝ)*ζ < ((J:ℝ)/ζ + 1)*ζ :=
    mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by positivity)) hζ
  rw [add_mul,div_mul_cancel₀ _ hζ.ne',one_mul] at hh
  refine ⟨I, Nat.ceil_pos.mpr (by positivity), h, ?_⟩
  linarith only [hh,hz,hJ]

/-- At every real accuracy in (0,1], the first radius can be taken
linear in the accuracy. The second radius and denominator are fixed. -/
theorem real_accuracy (hw : Kernel (Fin.append γ χ) n L w) (hn : a+5 ≤ n) (hL : 2 ≤ L)
    (A : Bil m) (c d : ZMod p → ℂ) (hc : ∀ x, ‖c x‖ ≤ 1) (hd : ∀ y, ‖d y‖ ≤ 1)
    (hb : eps a ≤ ‖𝔼 x, 𝔼 y, (w x:ℂ) * (w y:ℂ) * c x * d y *
      e (A (vec γ x) (vec γ y))‖)
    (hζ : 0 < ζ) (hz : ζ ≤ 1)
    (ht : Bohr (Fin.append γ χ) (eps (L+(2*a+4))*ζ/2) t)
    (hu : Bohr (Fin.append γ χ) (eps (L+(2*a+4))) u) :
    ∃ q : ℕ, 0 < q ∧ q ≤ 2^(2*a+4) ∧ ∃ b : ℤ, |A (vec γ t) (vec γ u) - b/(q:ℝ)| ≤ ζ := by
  obtain ⟨I,hI,hi,hi'⟩ := choose_length (2^(2*a+4)) hζ hz
  let : NeZero I := ⟨hI.ne'⟩
  refine inverse hw hn hL A c d hc hd hb (second_cost a) hζ hi ?_ (scale_bits L _).le ht hu
  have h : 0 ≤ eps (L+(2*a+4)) := by unfold eps; positivity
  linarith only [mul_le_mul_of_nonneg_right hi' h, scale_bits L (2*a+4)]

#print axioms inverse
#print axioms real_accuracy
end Cyclic.Orders.NearFour.Exact.WeylGrid
end
