import OrdersCoefficientsExactFourInitialWeight

/-! One multiplier-free test for every sufficiently localized kernel.
The offset is selected after the kernel has been specified. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Initial
open Finset Gowers Skew
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

lemma budget {n L : ℕ} (hn : 2 ≤ n) (hL : 10*n ≤ L) :
    eps (n+n+2) + (2:ℝ)^(3*n+6)*eps L + 2*eps L ≤ eps n/2*eps n := by
  have h₁ : (2:ℝ)^(3*n+6)*eps L ≤ eps (n+n+3) := by
    have he : 3*n+6+(n+n+3) ≤ L := by omega
    exact (mul_le_mul_of_nonneg_left (eps_le he) (by positivity)).trans_eq
      (ProductKernel.shift_bits _ _)
  have h₂ := eps_le (by omega : n+n+4 ≤ L)
  have hh (k : ℕ) : eps (n+n+k) = eps n*eps n/(2:ℝ)^k := by
    rw [Return.eps_add,Return.eps_add n n,show eps k = 1/(2:ℝ)^k from rfl,mul_one_div]
  rw [hh 3] at h₁
  rw [hh 4] at h₂
  rw [hh 2]
  linarith only [h₁,h₂]

variable {p r d e n L : ℕ} [Fact (Nat.Prime p)] {f : ZMod p → ℂ}
  {S : ZMod p → Prop} {ξ : ZMod p → ZMod p} {P : Finset (ZMod p)}
  {U : Fin d → ZMod p} {V : Fin e → ZMod p}

lemma test (hf : Bdd f) (l : ZMod p → ZMod p)
    (hn : 2 ≤ n) (hL : 10*n ≤ L) (hd : d ≤ 2^(2*n)) (hu : ∀ i, U i ∈ Set.range V)
    (hp : ∀ x ∈ P, InBox U n x) (hs : eps n ≤ Cube.pr S) (hξ : RowMass n S f ξ P)
    (htrans : ∀ a, S a → ∀ t, Bohr V (eps L) t →
      ‖chi (-ξ a) t - chi (-l t) a‖ ≤ (2:ℝ)^(3*n+6)*eps L) :
    Test L f V l := by
  intro w hw hm hfour hl
  have hrow := hξ.test (S := S) (fun _ => id) w hfour
    (fun ν hν => high hn hd hL hu (hp ν hν) hw hm hl)
  let g t := 𝔼 a, if S a then rowTest f a t * chi (-ξ a) t else 0
  let j t := 𝔼 a, if S a then rowTest f a t * chi (-l t) a else 0
  have hb : (0:ℝ) ≤ 2^(3*n+6)*eps L := mul_nonneg (by positivity) (eps_pos _).le
  have hsmall (t) (ht : Bohr V (eps L) t) :
      ‖g t-j t‖ ≤ (2:ℝ)^(3*n+6)*eps L :=
    transfer hf S t (fun a => chi (-ξ a) t) (fun a => chi (-l t) a) hb
      (fun a ha => htrans a ha t ht)
  have hbound (t) : ‖g t-j t‖ ≤ 2 := by
    apply transfer hf S t (fun a => chi (-ξ a) t) (fun a => chi (-l t) a) (by norm_num)
    intro a _
    exact (norm_sub_le _ _).trans (by simp; norm_num)
  have hcmp := compare hb hw hm hl g j hbound hsmall
  have hlow := (mul_le_mul_of_nonneg_left hs
    (show 0 ≤ eps n / 2 from div_nonneg (eps_pos _).le (by norm_num))).trans hrow
  have hmain : eps (n+n+2) ≤ (𝔼 t, (w t:ℂ)*j t).re := by
    have h₀ := (budget hn hL).trans (hlow.trans hcmp)
    exact le_of_add_le_add_right (le_of_add_le_add_right h₀)
  obtain ⟨α,hα⟩ := offset_sq hf S l hw hm (eps_pos _) hmain
  rw [← eps_pow] at hα
  exact ⟨α,(eps_le (by omega)).trans hα⟩

theorem of_coordinates (hf : Bdd f) (A : Fin r → ZMod p) (b : Fin r → ℝ) (c : ℝ)
    (m : ZMod p → Fin r → ℤ)
    (hn : 2 ≤ n) (hL : 10*n ≤ L) (hd : d ≤ 2^(2*n)) (hr : r ≤ 2^(2*n))
    (hu : ∀ i, U i ∈ Set.range V) (hp : ∀ x ∈ P, InBox U n x)
    (hs : eps n ≤ Cube.pr S) (hξ : RowMass n S f ξ P)
    (hV : Contains V A (fun i => round (b i))) (hc : (round c:ZMod p) ∈ Set.range V)
    (hm : ∀ x i, (m x i).natAbs ≤ 2^n)
    (he : ∀ x, S x → ((ξ x).val:ℝ) = c + ∑ i, b i * (center (A i*x) + m x i)) :
    Test L f V (left A (fun i => round (b i))) :=
  test hf _ hn hL hd hu hp hs hξ (fun x hx _ ht => phase (he x hx) (hm x) hr hV hc ht)

#print axioms of_coordinates
end Cyclic.Orders.NearFour.Exact.Initial
end
