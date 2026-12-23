import DescentSideCount
import DescentSideAlphabet
import DescentSideLogs

/-!
# Sharp logarithmic sides for the bounded-label theorem, §8.4

For arbitrarily large K the same example forces the quadratic logarithmic
rank bound and a rank-times-logarithmic-side bound in terms of the actual
alphabet size. The latter holds for arbitrary side lengths, including ones
beyond the range used for the rank bound.
-/
noncomputable section
namespace Cyclic.DescentSide
open Counting Cube DescentSharp Finset Denom.Exact
open scoped Classical
set_option autoImplicit false

variable {n b p L B M d : ℕ} {T : ℝ}

lemma log_corollary (hn : 2 ≤ n) (hb : 2 ≤ b) (hm : b^n ≤ M) (hM : M ≤ b^(n+n))
    (hw : 16*(n:ℝ)^2 ≤ lg b) (hT : 1 ≤ T) (h : b^((n-1)*n) ≤ (2*n*⌊T⌋₊+1)^d) :
    lg (2*(loss n:ℝ)) * lg M ≤ 100*d*lg (2*n*T+1) ∧
    ∀ C : ℕ, 625*C ≤ n → (d:ℝ) ≤ C*(lg (2*(loss n:ℝ)))^2 →
      lg M ≤ 200*C*lg (2*(loss n:ℝ))*lg T := by
  have hc := log_sum_count hn (by omega) hT h
  have ha := alphabet_logs hn hb hm hM
  constructor
  · linarith only [ha,hc]
  intro C hC hd
  have hl : 0 < lg (2*(loss n:ℝ)) := by rw [lg_loss]; positivity
  have ht : 0 ≤ lg T := Real.logb_nonneg (by norm_num) hT
  have he := absorb hn hC hd hw hT hc
  apply le_of_mul_le_mul_left _ hl
  linarith only [ha,he,mul_le_mul_of_nonneg_right hd ht]

variable [NeZero p] [NeZero b]

lemma dense_at_scale (hp : limit n b < p) (hb : b = radix n L)
    (F : ZMod p → Prop)
    (hF : size (ZMod p)/(2:ℝ)^(bits n * L) ≤ num (fun x => x ∈ domain n b p ∧ F x)) :
    DescentSharp.Dense {x : Grid n b | F (encode p x)} := by
  apply dense_preimage hp (L := L+n+1) hb F
  exact le_trans (div_le_div_of_nonneg_left (size_nonneg _) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (by omega)))) hF

lemma transfer_rank {w : Index n → ℤ} (hp : limit n b < p) (hb : b = radix n L)
    (hr : Rank b B w) : Forces (domain n b p) (pull b w) (bits n) L B (n^2) := by
  intro d P hP
  let F := fun x : ZMod p => IBox B P (pull b w x : ℚ)
  apply hr _ (dense_at_scale hp hb F hP) d P
  intro x hx
  change IBox B P (pull b w (encode p x) : ℚ) at hx
  rwa [pull_encode hp] at hx

def Tradeoff (n L : ℕ) (A : ZMod p → Prop) (q : ZMod p → ℤ) : Prop :=
  let M := Cyclic.symbols A q
  let K := (loss n : ℝ)
  ∀ (T : ℝ), 1 ≤ T → ∀ (d : ℕ) (P : Fin d → ℚ) (U : Finset (ZMod p)),
    size (ZMod p)/K^L ≤ len U →
    (∀ x ∈ U, A x ∧ Boxed T P (q x)) →
    lg (2*K) * lg M ≤ 100*d*lg (2*n*T+1) ∧
    ∀ C : ℕ, 625*C ≤ n → (d:ℝ) ≤ C*(lg (2*K))^2 → lg M ≤ 200*C*lg (2*K)*lg T

theorem transfer_side {w : Index n → ℤ} (hn : 2 ≤ n) (hp : limit n b < p)
    (hb : b = radix n L) (hs : Separates b w) :
    Tradeoff n L (domain n b p) (pull b w) := by
  have hb' : 2 ≤ b := hb.symm ▸ radix_ge n L
  obtain ⟨hm,hM⟩ := alphabet (by omega) hb' hp hs
  intro T hT d P U hU hP
  rw [loss,Nat.cast_pow,Nat.cast_ofNat,← pow_mul] at hU
  let F := fun x : ZMod p => Boxed T P (pull b w x)
  have hu : len U ≤ num (fun x => x ∈ domain n b p ∧ F x) := by
    apply Nat.cast_le.mpr
    exact card_le_card (fun x hx => (@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
      ⟨mem_univ _,hP x hx⟩)
  have he := dense_at_scale hp hb F (hU.trans hu)
  apply log_corollary hn hb' hm hM (by rw [hb]; exact log_radix n L) hT
  apply count (by omega) (by omega) hs he P
  intro t ht
  change Boxed T P (pull b w (encode p t)) at ht
  rwa [pull_encode hp] at ht

/-- The prime and the set precede even the arbitrary side-bit parameter
B for the rank obstruction. The sum count is uniform in the real side T. -/
theorem sharp (n L : ℕ) (hn : 2 ≤ n) :
    n < loss n ∧ (Nat.log 2 (2 * loss n))^2 ≤ 625 * n^2 ∧
    ∃ (p : ℕ) (hp : Nat.Prime p), letI : NeZero p := ⟨hp.ne_zero⟩
      p ≤ 2 ^ primeBits n (L+n+1) ∧ ∃ A : ZMod p → Prop, ∀ B : ℕ, ∃ q : ZMod p → ℤ,
        (∀ t, internal A t → delta q t = 0) ∧
        size (ZMod p)^4/(loss n:ℝ) ≤ cubeCount A (fun x => (q x : ℚ)) ∧
        radix n L ^ n ≤ Cyclic.symbols A q ∧ Cyclic.symbols A q ≤ radix n L ^ (n+n) ∧
        Forces A q (bits n) L B (n^2) ∧ Tradeoff n L A q := by
  let b := radix n L
  have hb : 2 ≤ b := radix_ge n L
  let : NeZero b := ⟨by omega⟩
  obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (limit n b)
    (by unfold limit; positivity)
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨h₁,h₂⟩ := rank_scale n (by omega)
  refine ⟨h₁,h₂,p,hp,hu.trans_eq (prime_scale n (L+n+1)),domain n b p,?_⟩
  intro B
  obtain ⟨w,hr,hs⟩ := encode_both n b B
  obtain ⟨hm,hM⟩ := alphabet (by omega) hb hl hs
  refine ⟨pull b w,all_exact hl w,?_,hm,hM,transfer_rank hl rfl hr,transfer_side hn hl rfl hs⟩
  rw [loss,Nat.cast_pow,Nat.cast_ofNat]
  exact many_cubes hl w (domain_mass hl hu)

/-- Specialization to any fixed exponent S for logarithmic sides in
the rank obstruction, retaining the unconditional side tradeoff for every
box and every rank. R is an arbitrary lower threshold. -/
theorem sharp_log (L S R : ℕ) :
    ∃ n : ℕ, R < n ∧ n < loss n ∧
    ∃ (p : ℕ) (hp : Nat.Prime p), letI : NeZero p := ⟨hp.ne_zero⟩
      ∃ (A : ZMod p → Prop) (q : ZMod p → ℤ),
        (∀ t, internal A t → delta q t = 0) ∧
        size (ZMod p)^4/(loss n:ℝ) ≤ cubeCount A (fun x => (q x : ℚ)) ∧
        radix n L ^ n ≤ Cyclic.symbols A q ∧ Cyclic.symbols A q ≤ radix n L ^ (n+n) ∧
        Tradeoff n L A q ∧
        ∀ (d : ℕ) (P : Fin d → ℚ) (U : Finset (ZMod p)),
          size (ZMod p)/(loss n:ℝ)^L ≤ len U →
          (∀ x ∈ U, A x ∧ IBox (sideBits (Cyclic.symbols A q) (loss n) S) P (q x : ℚ)) →
          (Nat.log 2 (2*loss n))^2 ≤ 625*d := by
  let n := R+2
  obtain ⟨hk,hr,p,hp,_,A,hA⟩ := sharp n L (by omega)
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨q,hq,hc,hm,hM,hf,ht⟩ := hA (sideBits p (loss n) S)
  refine ⟨n,by omega,hk,p,hp,A,q,hq,hc,hm,hM,ht,?_⟩
  intro d P U hU hP
  rw [loss,Nat.cast_pow,Nat.cast_ofNat,← pow_mul] at hU
  exact hr.trans (Nat.mul_le_mul_left _
    ((hf.mono (side_bound A q (loss n) S) le_rfl).subset P U hU hP))

#print axioms log_corollary
#print axioms transfer_side
#print axioms sharp
#print axioms sharp_log

end Cyclic.DescentSide
