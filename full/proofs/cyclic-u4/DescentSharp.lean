import DescentSharpTransfer
import Mathlib.NumberTheory.Bertrand

/-!
# The rank order is sharp for zero error (§8.4)

All labels are integers, and the modulus is prime. The construction fixes
the prime and the set before the bit bound for the side. The integer
encoding of the coordinate products may then depend on that bound.
-/
noncomputable section
namespace Cyclic.DescentSharp
open Counting Cube Finset Denom.Exact
open scoped Classical
set_option autoImplicit false

def loss (n : ℕ) := 2 ^ bits n
def primeBits (n L : ℕ) := (bits n * L + 3)*(n+n)+1

lemma prime_scale (n L : ℕ) : 2 * limit n (width n L) = 2 ^ primeBits n L := by
  simp only [limit,width,primeBits]
  rw [← pow_succ' 2 (bits n * L + 2),← pow_mul,← pow_succ']

lemma rank_scale (n : ℕ) (hn : 1 ≤ n) :
    n < loss n ∧ (Nat.log 2 (2 * loss n))^2 ≤ 625 * n^2 := by
  constructor
  · apply Nat.lt_of_le_of_lt (m := bits n)
    · unfold bits; omega
    · exact Nat.lt_two_pow_self
  · rw [loss,← pow_succ',Nat.log_pow (by decide)]
    have h : bits n + 1 ≤ 25 * n := by unfold bits; omega
    exact (Nat.pow_le_pow_left h 2).trans_eq (by ring)

/-- The finite construction. A single A works for every bit bound B.
The density and cardinality bounds are in the entire ambient group. -/
theorem sharp (n L : ℕ) (hn : 1 ≤ n) :
    n < loss n ∧ (Nat.log 2 (2 * loss n))^2 ≤ 625 * n^2 ∧
    ∃ (p : ℕ) (hp : Nat.Prime p), letI : NeZero p := ⟨hp.ne_zero⟩
      p ≤ 2 ^ primeBits n L ∧ ∃ A : ZMod p → Prop, ∀ B : ℕ, ∃ q : ZMod p → ℤ,
        (∀ t, internal A t → delta q t = 0) ∧
        size (ZMod p)^4/(2:ℝ)^bits n ≤ cubeCount A (fun x => (q x : ℚ)) ∧
        Forces A q (bits n) L B (n^2) := by
  let b := width n L
  have hb : 0 < b := width_pos n L
  let : NeZero b := ⟨hb.ne'⟩
  obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (limit n b)
    (by unfold limit; positivity)
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨h₁,h₂⟩ := rank_scale n hn
  refine ⟨h₁,h₂,p,hp,hu.trans_eq (prime_scale n L),domain n b p,?_⟩
  intro B
  obtain ⟨w,hw⟩ := transfer hl (L := L) rfl B
  exact ⟨pull b w,all_exact hl w,many_cubes hl w (domain_mass hl hu),hw⟩

variable {p : ℕ} [NeZero p]

def sideBits (M K S : ℕ) := (3 + Nat.log 2 (2*M*K))^S

lemma side_bound (A : ZMod p → Prop) (q : ZMod p → ℤ) (K S : ℕ) :
    sideBits (Cyclic.symbols A q) K S ≤ sideBits p K S := by
  have h : Cyclic.symbols A q ≤ p := by
    unfold Cyclic.symbols
    exact (@Finset.card_image_le _ _ _ q (fun a b => Classical.propDecidable (a=b))).trans
      ((card_le_univ _).trans_eq (ZMod.card p))
  unfold sideBits
  exact Nat.pow_le_pow_left (Nat.add_le_add_left
    (Nat.log_mono_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h))) _) _

lemma Forces.subset {A : ZMod p → Prop} {q : ZMod p → ℤ} {k L B r d : ℕ}
    (h : Forces A q k L B r) (P : Fin d → ℚ) (T : Finset (ZMod p))
    (hT : size (ZMod p)/(2:ℝ)^(k*L) ≤ len T)
    (hP : ∀ x ∈ T, A x ∧ IBox B P (q x : ℚ)) : r ≤ d := by
  apply h d P
  apply hT.trans
  apply Nat.cast_le.mpr
  exact card_le_card (fun x hx => (@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
    ⟨mem_univ _,hP x hx⟩)

/-- For every fixed retention exponent L and logarithmic side exponent S,
there are arbitrarily large K for which every box covering the prescribed
number of values (counted on inputs) has rank at least log₂(2K)²/625,
with the integer logarithm. M is the actual number of distinct labels. -/
theorem sharp_log (L S R : ℕ) :
    ∃ K : ℕ, R < K ∧ 2 ≤ K ∧
    ∃ (p : ℕ) (hp : Nat.Prime p), letI : NeZero p := ⟨hp.ne_zero⟩
      ∃ (A : ZMod p → Prop) (q : ZMod p → ℤ),
        (∀ t, internal A t → delta q t = 0) ∧
        size (ZMod p)^4/(K:ℝ) ≤ cubeCount A (fun x => (q x : ℚ)) ∧
        ∀ (d : ℕ) (P : Fin d → ℚ) (T : Finset (ZMod p)),
          size (ZMod p)/(K:ℝ)^L ≤ len T →
          (∀ x ∈ T, A x ∧ IBox (sideBits (Cyclic.symbols A q) K S) P (q x : ℚ)) →
          (Nat.log 2 (2*K))^2 ≤ 625*d := by
  let n := R+1
  obtain ⟨hk,hr,p,hp,_,A,hA⟩ := sharp n L (by omega)
  let : NeZero p := ⟨hp.ne_zero⟩
  let K := loss n
  obtain ⟨q,hq,hc,hf⟩ := hA (sideBits p K S)
  have he : (K:ℝ) = 2 ^ bits n := by simp [K,loss]
  refine ⟨K,by unfold K; omega,by unfold K; omega,p,hp,A,q,hq,by rwa [he],?_⟩
  intro d P T hT hP
  rw [he,← pow_mul] at hT
  exact hr.trans (Nat.mul_le_mul_left _ ((hf.mono (side_bound A q K S) le_rfl).subset P T hT hP))

#print axioms sharp
#print axioms sharp_log

end Cyclic.DescentSharp
