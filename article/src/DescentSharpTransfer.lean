import DescentSharpCubes

/-! Density conversion between the digit grid and the cyclic group. -/
noncomputable section
namespace Cyclic.DescentSharp
open Counting Cube Finset Denom.Exact
open scoped Classical
set_option autoImplicit false

variable {n b p L : ℕ}

lemma grid_size (n b : ℕ) : size (Grid n b) = (b:ℝ)^(n+n) := by
  simp only [Grid,Word,size,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_pow,pow_add]

lemma limit_size (n b : ℕ) : (limit n b : ℝ) = 2^(n+n) * size (Grid n b) := by
  simp only [limit,grid_size,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,mul_pow]

lemma grid_le (n b : ℕ) : size (Grid n b) ≤ (limit n b : ℝ) := by
  rw [limit_size]
  exact le_mul_of_one_le_left (size_nonneg _) (one_le_pow₀ (by norm_num))

def width (n L : ℕ) := 2^(bits n * L + 2)

lemma width_pos (n L : ℕ) : 0 < width n L := by unfold width; positivity

lemma width_eq (n L : ℕ) : (width n L : ℝ) = 2^(bits n * L) * 4 := by
  rw [width,pow_add]
  push_cast
  norm_num

variable [NeZero p] [NeZero b]

lemma domain_size (hp : limit n b < p) : size (Grid n b) ≤ num (domain n b p) := by
  have ht : size (Grid n b) = num (fun _ : Grid n b => True) := by simp [num,size]
  rw [ht]
  exact num_inj (encode p) (fun x _ => domain_mem p x)
    (fun _ _ _ _ h => encode_injective hp h)

lemma cyclic_size (p : ℕ) [NeZero p] : size (ZMod p) = (p:ℝ) := by simp [size,ZMod.card]

lemma domain_mass (hp : limit n b < p) (hu : p ≤ 2 * limit n b) :
    size (ZMod p)/(2:ℝ)^(2*n+1) ≤ num (domain n b p) := by
  apply le_trans _ (domain_size hp)
  rw [cyclic_size,div_le_iff₀ (by positivity),two_mul,pow_succ]
  have h : (p:ℝ) ≤ 2 * (limit n b : ℝ) := by exact_mod_cast hu
  rw [limit_size] at h
  exact h.trans_eq (by ring)

lemma dense_preimage (hp : limit n b < p) (hb : b = width n L)
    (F : ZMod p → Prop)
    (hF : size (ZMod p)/(2:ℝ)^(bits n * L) ≤ num (fun x => x ∈ domain n b p ∧ F x)) :
    Dense {x : Grid n b | F (encode p x)} := by
  let E := {x : Grid n b | F (encode p x)}
  have h : num (fun x => x ∈ domain n b p ∧ F x) ≤ num E := by
    apply num_inj (decode n b)
    · intro x hx
      change F (encode p (decode n b x))
      rw [encode_decode hp hx.1]
      exact hx.2
    · intro x y hx hy he
      exact (encode_decode hp hx.1).symm.trans
        ((congrArg (encode p) he).trans (encode_decode hp hy.1))
  have h₁ := (div_le_iff₀ (by positivity)).mp (hF.trans h)
  rw [cyclic_size] at h₁
  have h₂ : size (Grid n b) < (p:ℝ) :=
    (grid_le n b).trans_lt (by exact_mod_cast hp)
  have hb' : (b:ℝ) = 2^(bits n * L) * 4 := by rw [hb,width_eq]
  change 2 * size (Grid n b) < num E * (b:ℝ)
  rw [hb',← mul_assoc]
  linarith only [h₁,h₂,size_nonneg (Grid n b)]

/-- The large-set quantifier is phrased using the full preimage of a
given box, which also contains every subset covered by it. -/
def Forces (A : ZMod p → Prop) (q : ZMod p → ℤ) (k L B r : ℕ) : Prop :=
  ∀ (d : ℕ) (P : Fin d → ℚ), size (ZMod p)/(2:ℝ)^(k * L) ≤
    num (fun x => A x ∧ IBox B P (q x : ℚ)) → r ≤ d

lemma Forces.mono {A : ZMod p → Prop} {q : ZMod p → ℤ} {k B B' r r' : ℕ}
    (h : Forces A q k L B r) (hB : B' ≤ B) (hr : r' ≤ r) :
    Forces A q k L B' r' := by
  intro d P hP
  exact hr.trans (h d P (hP.trans (num_mono fun _ hx => ⟨hx.1,hx.2.mono hB⟩)))

theorem transfer (hp : limit n b < p) (hb : b = width n L) (B : ℕ) :
    ∃ w : Index n → ℤ, Forces (domain n b p) (pull b w) (bits n) L B (n^2) := by
  obtain ⟨w,hw⟩ := grid_rank n b B
  refine ⟨w,?_⟩
  intro d P hP
  let F := fun x : ZMod p => IBox B P (pull b w x : ℚ)
  have hE := dense_preimage hp hb F hP
  apply hw _ hE d P
  intro x hx
  change IBox B P (pull b w (encode p x) : ℚ) at hx
  rwa [pull_encode hp] at hx

#print axioms dense_preimage
#print axioms transfer

end Cyclic.DescentSharp
