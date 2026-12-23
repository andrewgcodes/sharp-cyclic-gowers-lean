import DenomScalarObserve

/-! A finite alphabet of all bounded relations and an observation
calibrated for both the error box and these tests. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Cyclic.Denom.Scalar
open Counting Cube Exact
set_option autoImplicit false

variable {V : Type} [AddCommGroup V]
variable {ι : Type} [Fintype ι]
variable {a b d k l n r : ℕ}


def tuples {X : Type} (S : Finset X) (t : ℕ) : Finset (Fin t → X) :=
  Fintype.piFinset (fun _ => S)

theorem tuples_card {X : Type} (S : Finset X) (t : ℕ) :
    (tuples S t).card = S.card^t := by simp [tuples,Fintype.card_piFinset]

def levels (b : ℕ) : Finset ℤ := Icc (-((2^b:ℕ):ℤ)) ((2^b:ℕ):ℤ)

theorem levels_card (b : ℕ) : (levels b).card ≤ 2^(b+2) := by
  rw [levels,Int.card_Icc,pow_add]
  have h := Nat.one_le_two_pow (n := b)
  norm_num only [show (2:ℕ)^2 = 4 by decide]
  omega

def wordsOf (S : Finset V) (b t : ℕ) : Finset V :=
  (tuples S t ×ˢ tuples (levels b) t).image (fun v => ev v.1 v.2)

def tests (S : Finset V) (b r : ℕ) := (range (r+1)).biUnion (wordsOf S b)

theorem mem_tests {S : Finset V} {P : Fin d → V} {x : V}
    (hd : d ≤ r) (hp : ∀ i, P i ∈ S) (hx : IBox b P x) : x ∈ tests S b r := by
  obtain ⟨z,hz,rfl⟩ := hx
  refine mem_biUnion.mpr ⟨d,mem_range.mpr (Nat.lt_succ_of_le hd),
    mem_image.mpr ⟨(P,z),mem_product.mpr ⟨Fintype.mem_piFinset.mpr hp,?_⟩,rfl⟩⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  have h := hz i
  rw [levels,mem_Icc]
  dsimp only
  omega

def countBits (n b r : ℕ) := (r+1)+(n+(b+2))*r

theorem tests_card {S : Finset V} (hs : S.card ≤ 2^n) (b r : ℕ) :
    (tests S b r).card ≤ 2^(countBits n b r) := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _ ∈ range (r+1), (2:ℕ)^((n+(b+2))*r) := by
      apply sum_le_sum
      intro t ht
      apply card_image_le.trans
      rw [card_product,tuples_card,tuples_card,← mul_pow]
      have he : S.card*(levels b).card ≤ 2^(n+(b+2)) := by
        rw [pow_add]
        exact Nat.mul_le_mul hs (levels_card _)
      apply (Nat.pow_le_pow_left he t).trans
      rw [pow_mul]
      exact Nat.pow_le_pow_right (by positivity) (Nat.le_of_lt_succ (mem_range.mp ht))
    _ ≤ _ := by
      rw [sum_const,card_range,smul_eq_mul,countBits,pow_add]
      exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le

/-- All scale choices are made before the character is selected. -/
def scaleBits (n d b r : ℕ) := 4 + n + d + b + r + countBits n b r

def period (m : ℕ) : ℕ := 2^(5*m)
def threshold (m : ℕ) : ℝ := 2^(7*m)
def testLimit (m : ℕ) : ℕ := 2^(2*m)

theorem period_pos (m : ℕ) : 0 < period m := by unfold period; positivity
theorem threshold_pos (m : ℕ) : 0 < threshold m := by unfold threshold; positivity

theorem scaled_observation [Module ℚ V] {S : Finset V} (hs : S.card ≤ 2^n)
    (P : Fin d → V) (b r : ℕ) :
    let m := scaleBits n d b r
    ∃ φ : Character V, (∀ i, |φ (P i)-round (φ (P i))| ≤ 1/threshold m) ∧
      ∀ v ∈ tests S b r, ∀ z : ℤ, |φ v-z| ≤ 1/(16*testLimit m) →
        Resolves P (16*m+d) (testLimit m) v := by
  intro m
  have hD : d ≤ m := by unfold m scaleBits; omega
  have hR : countBits n b r ≤ m := by unfold m scaleBits; omega
  have hm : 4 ≤ m := by unfold m scaleBits; omega
  have h₁ : (16:ℕ) ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have h₂ : d ≤ 2^m := hD.trans Nat.lt_two_pow_self.le
  apply observe P _ _ _ _ (threshold_pos _) (by unfold testLimit; positivity)
  · have he : (16:ℝ) ≤ 2^m := by exact_mod_cast h₁
    have hf : (d:ℝ) ≤ 2^m := by exact_mod_cast h₂
    rw [Nat.cast_pow,Nat.cast_ofNat,threshold]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul he hf (by positivity) (by positivity))
      (sq_nonneg _)).trans_eq
    rw [← pow_mul, ← pow_add, ← pow_add]
    congr 1
    omega
  · apply (Nat.mul_le_mul h₁ ((tests_card hs b r).trans
      (Nat.pow_le_pow_right (by decide) hR))).trans_eq
    rw [testLimit, ← pow_add,two_mul]

#print axioms tests_card
#print axioms scaled_observation

end Cyclic.Denom.Scalar
end
