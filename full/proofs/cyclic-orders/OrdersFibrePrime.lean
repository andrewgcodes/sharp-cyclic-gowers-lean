import OrdersFibreScale

/-! Arbitrary fixed-order Fourier descent. No lower-order inverse theorem
is required. All thresholds are chosen before the prime and the input. -/
noncomputable section
namespace Cyclic.Orders.Fibre
open Finset Gowers Gowers.Glue Counting
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

variable {p d k r : ℕ} [NeZero p] {H : Type} [AddCommGroup H] [Fintype H]


variable {T : Family} {D : Geometry} {A B : ℕ}

def RealBound (s : ℕ) (T : Family) (C : ℕ) :=
  ∀ n : ℕ, 2 ≤ n → ∃ P : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], P ≤ p →
    ∀ {f : ZMod p → ℝ}, unit f → bit n ≤ U s (fun x => ↑(f x)) →
    ∃ g : ZMod p → ℂ, T (n^C) g ∧ Bdd g ∧ bit (n*C) ≤ corr (fun x => ↑(f x)) g

def Prime (s : ℕ) (T : Family) :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ P : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], P ≤ p → ∀ {f : ZMod p → ℂ},
      Bdd f → bit n ≤ U s f →
      ∃ g : ZMod p → ℂ, T (n^C) g ∧ Bdd g ∧ bit (n*C) ≤ corr f g

theorem real_two (ht : ProductAt r T) : ∃ C : ℕ, 1 ≤ C ∧ RealBound 2 T C := by
  obtain ⟨e,he⟩ := ht.character
  refine ⟨e+2,by omega,fun n hn => ⟨0,?_⟩⟩
  intro p _ _ f hf hu
  obtain ⟨ξ,hξ⟩ := U2_correlation (f := fun x => ↑(f x)) (fun x => by
    rw [Complex.norm_real,Real.norm_eq_abs]; exact hf x)
  have hsize : e ≤ n^(e+2) :=
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hn _)).trans (bound_pow hn (by omega))
  refine ⟨_,ht.mono (he ξ) hsize,fun x => by simp,?_⟩
  apply le_trans _ hξ
  apply le_trans _ (pow_le_pow_left₀ (bit_pos _).le hu 2)
  rw [bit_pow]
  exact bit_mono (Nat.mul_le_mul_left n (by omega))

lemma diag_pos (k : ℕ) : 1 ≤ copiesDiag k :=
  Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Nat.factorial_pos _).ne')

theorem real_next (ht : ProductAt r T) (ha : 1 ≤ A) (h : Local r T A B)
    (hd : 1 ≤ d) (hr : d ≤ r) {C : ℕ} (ih : RealBound (d+1) T C) :
    ∃ C' : ℕ, 1 ≤ C' ∧ RealBound (d+2) T C' := by
  obtain ⟨c,hc⟩ := ht.product
  let M := 2^(d+2)
  let N := M*A*copiesDiag (d+1)
  let E := (M+1)*B + (N+1)*C + 1
  let R := E*c + N*C + 1
  have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (by unfold M; positivity)
  have hN : 1 ≤ N := Nat.mul_pos (Nat.mul_pos hM ha) (diag_pos _)
  refine ⟨R,by unfold R; omega,fun n hn => ?_⟩
  obtain ⟨P,hP⟩ := h (n*M) (hn.trans (Nat.le_mul_of_pos_right _ hM))
  obtain ⟨Q,hQ⟩ := ih (n*N) (hn.trans (Nat.le_mul_of_pos_right _ hN))
  refine ⟨max (d+2) (max P Q),?_⟩
  intro p _ hp f hf hu
  obtain ⟨hlarge,hpq⟩ := max_le_iff.mp hp
  obtain ⟨hp₁,hp₂⟩ := max_le_iff.mp hpq
  obtain ⟨G,hG,hg,hi⟩ := hP hp₁ hd hr hf (energy_from_U (d+1) hu)
  obtain ⟨a,b,hb⟩ := diagonal_lemma (Nat.succ_pos d) hlarge hf
    (bit_pos _).le (B := G) hi
  let V := diagonalProduct G a b
  have hv : unit V := diagonalProduct_bound hg a b
  have hnext : bit (n*N) ≤ U (d+1) (fun x => ↑(f x * V x)) := by
    rw [bit_pow] at hb
    rw [show n*N = n*M*A*copiesDiag (d+1) by unfold N; simp only [Nat.mul_assoc]]
    exact hb
  obtain ⟨F,hF,hf',hf''⟩ := hQ hp₂ (unit_product hf hv) hnext
  have hge : (n*M)^B ≤ n^E :=
    (Nat.pow_le_pow_left (stretch hn M) B).trans (by
      rw [← pow_mul]; exact bound_pow hn (by unfold E; omega))
  have hfe : (n*N)^C ≤ n^E :=
    (Nat.pow_le_pow_left (stretch hn N) C).trans (by
      rw [← pow_mul]; exact bound_pow hn (by unfold E; omega))
  have hE : 2 ≤ n^E := hn.trans (le_self_pow₀ (by omega) (by unfold E; omega))
  have hh := hc hlarge hd hr hE (ht.mono hG hge) hg (ht.mono hF hfe) hf' a b
  rw [← pow_mul] at hh
  refine ⟨_,ht.mono hh (bound_pow hn (by unfold R; omega)),?_,?_⟩
  · intro x
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_one₀ (hv _) (norm_nonneg _) (hf' _)
  · have hr' : n*N*C ≤ n*R := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left n (by unfold R; omega)
    apply (bit_mono hr').trans
    simpa only [corr,Complex.ofReal_mul,mul_assoc,V] using hf''

theorem real_descend (ht : ProductAt r T) (ha : 1 ≤ A) (h : Local r T A B)
    (d : ℕ) (hd : d ≤ r) : ∃ C : ℕ, 1 ≤ C ∧ RealBound (d+2) T C := by
  induction d with
  | zero => exact real_two ht
  | succ d ih =>
    obtain ⟨C,_,hC⟩ := ih (by omega)
    exact real_next ht ha h (Nat.succ_pos d) hd hC

theorem complex_of_real (ht : ProductAt r T) {s C : ℕ} (hC : 1 ≤ C)
    (h : RealBound s T C) : Prime s T := by
  refine ⟨2*C,by omega,fun n hn => ?_⟩
  obtain ⟨P,hP⟩ := h (n+1) (by omega)
  refine ⟨P,?_⟩
  intro p _ hp f hf hu
  let R := fun g : ZMod p → ℂ => T ((n+1)^C) g ∧ Bdd g
  have hreal (u : ZMod p → ℝ) (hb : unit u) (hh : bit n / 2 ≤ U s (fun x => ↑(u x))) :
      ∃ g, R g ∧ bit ((n+1)*C) ≤ corr (fun x => ↑(u x)) g := by
    obtain ⟨g,hg,hb',hc⟩ := hP hp hb ((bit_succ n).le.trans hh)
    exact ⟨g,⟨hg,hb'⟩,hc⟩
  have hconj (g : ZMod p → ℂ) (hg : R g) : R (fun x => conj (g x)) :=
    ⟨ht.conjugate hg.1, fun x => by rw [Complex.norm_conj]; exact hg.2 x⟩
  obtain ⟨g,⟨hg,hb⟩,hc⟩ := real_reduction s hreal hconj hf hu
  refine ⟨g,ht.mono hg ?_,hb,(bit_mono ?_).trans hc⟩
  · rw [pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith : n+1 ≤ n^2) C
  · rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right C (by omega)

theorem prime (hr : 1 ≤ r) (h : GeometryAt r D T) (ht : ProductAt r T) :
    Prime (r+2) T := by
  obtain ⟨A,B,hA,_,hL⟩ := local_glue hr h ht
  obtain ⟨C,hC,hR⟩ := real_descend ht hA hL r le_rfl
  exact complex_of_real ht hC hR

#print axioms real_descend
#print axioms prime
end Cyclic.Orders.Fibre
end
