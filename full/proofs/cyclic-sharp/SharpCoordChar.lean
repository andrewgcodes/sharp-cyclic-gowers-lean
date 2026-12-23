import SharpDefs

/-! Duality of the finite product grid, with the given integral frequency labels. -/
noncomputable section
namespace Cyclic.Sharp
open Finset
open scoped Pointwise BigOperators ComplexConjugate
set_option autoImplicit false

variable {p d : ℕ} {S : Finset (Z d)} {k l : Z d}

@[simp] lemma red_zero (p d : ℕ) : red p (0 : Z d) = 0 := by ext; simp [red]
lemma red_add (p : ℕ) (k l : Z d) : red p (k+l) = red p k + red p l := by ext; simp [red]
lemma red_neg (p : ℕ) (k : Z d) : red p (-k) = -red p k := by ext; simp [red]
lemma red_sub (p : ℕ) (k l : Z d) : red p (k-l) = red p k - red p l := by ext; simp [red]

lemma red_inj (hs : honest p (diff S)) (hk : k ∈ S) (hl : l ∈ S) :
    red p k = red p l ↔ k = l := by
  refine ⟨fun he => sub_eq_zero.mp (hs _ (sub_mem_sub hk hl) ?_), fun e => congrArg _ e⟩
  rw [red_sub,he,sub_self]

variable [NeZero p]

lemma char_eq (k x : Grid p d) :
    char k x = ZMod.stdAddChar (∑ i, k i * x i) := by
  suffices ∀ s : Finset (Fin d), (∏ i ∈ s, Gowers.chi (k i) (x i)) =
      ZMod.stdAddChar (∑ i ∈ s, k i * x i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi,prod_insert hi,ih,AddChar.map_add_eq_mul]; rfl

lemma char_comm (k x : Grid p d) : char k x = char x k := by
  simp only [char_eq,mul_comm]

@[simp] lemma char_zero (k : Grid p d) : char k 0 = 1 := by simp [char]
@[simp] lemma char_zero_left (x : Grid p d) : char 0 x = 1 := by rw [char_comm,char_zero]

@[simp] lemma norm_char (k x : Grid p d) : ‖char k x‖ = 1 := by
  simp [char,norm_prod]

lemma char_add (k x y : Grid p d) : char k (x+y) = char k x * char k y := by
  simp only [char,Pi.add_apply,Gowers.chi_add,prod_mul_distrib]

lemma char_add_left (k l x : Grid p d) : char (k+l) x = char k x * char l x := by
  rw [char_comm,char_add,char_comm x k,char_comm x l]

lemma char_neg (k x : Grid p d) : char k (-x) = conj (char k x) := by
  simp only [char,Pi.neg_apply,Gowers.chi_neg,map_prod]

lemma char_neg_left (k x : Grid p d) : char (-k) x = conj (char k x) := by
  rw [char_comm,char_neg,char_comm]

lemma char_sub (k x y : Grid p d) : char k (x-y) = char k x * conj (char k y) := by
  rw [sub_eq_add_neg,char_add,char_neg]

lemma char_sub_left (k l x : Grid p d) : char (k-l) x = char k x * conj (char l x) := by
  rw [sub_eq_add_neg,char_add_left,char_neg_left]

@[simp] lemma char_mul_conj (k x : Grid p d) : char k x * conj (char k x) = 1 := by
  rw [← char_sub,sub_self,char_zero]

lemma char_sum (x : Grid p d) :
    (∑ k, char k x) = if x = 0 then (Fintype.card (Grid p d) : ℂ) else 0 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [if_neg hx]
  have h : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨i,hi⟩ := h
  unfold char
  rw [← Fintype.prod_sum (fun (j : Fin d) (b : ZMod p) => Gowers.chi b (x j))]
  exact prod_eq_zero (mem_univ i) (by rw [Gowers.chi_orthogonal,if_neg hi])

lemma char_expect (k : Grid p d) : (𝔼 x, char k x) = if k = 0 then (1 : ℂ) else 0 := by
  rw [Fintype.expect_eq_sum_div_card]
  simp only [char_comm k,char_sum]
  split <;> simp

lemma char_orthogonal (k l : Grid p d) :
    (𝔼 x, char k x * conj (char l x)) = if k = l then (1 : ℂ) else 0 := by
  simp only [← char_sub_left,char_expect,sub_eq_zero]

@[simp] lemma phase_zero (k : Z d) : phase k (0 : Grid p d) = 1 := char_zero _
@[simp] lemma phase_zero_left (x : Grid p d) : phase 0 x = 1 := by simp [phase]
@[simp] lemma norm_phase (k : Z d) (x : Grid p d) : ‖phase k x‖ = 1 := norm_char _ _

lemma phase_add (k : Z d) (x y : Grid p d) : phase k (x+y) = phase k x * phase k y :=
  char_add _ _ _
lemma phase_add_left (k l : Z d) (x : Grid p d) : phase (k+l) x = phase k x * phase l x := by
  simp only [phase,red_add,char_add_left]
lemma phase_neg (k : Z d) (x : Grid p d) : phase k (-x) = conj (phase k x) :=
  char_neg _ _
lemma phase_neg_left (k : Z d) (x : Grid p d) : phase (-k) x = conj (phase k x) := by
  rw [phase,red_neg,char_neg_left]; rfl
lemma phase_sub (k : Z d) (x y : Grid p d) : phase k (x-y) = phase k x * conj (phase k y) :=
  char_sub _ _ _
lemma phase_sub_left (k l : Z d) (x : Grid p d) : phase (k-l) x = phase k x * conj (phase l x) := by
  simp only [phase,red_sub,char_sub_left]
@[simp] lemma phase_mul_conj (k : Z d) (x : Grid p d) : phase k x * conj (phase k x) = 1 :=
  char_mul_conj _ _

lemma phase_expect (k : Z d) :
    (𝔼 x : Grid p d, phase k x) = if red p k = 0 then (1 : ℂ) else 0 :=
  char_expect _

lemma phase_expect_of_mem (hs : honest p S) (hk : k ∈ S) :
    (𝔼 x : Grid p d, phase k x) = if k = 0 then (1 : ℂ) else 0 := by
  simp only [phase_expect,show red p k = 0 ↔ k = 0 from ⟨hs k hk,fun h => by rw [h,red_zero]⟩]

lemma phase_orthogonal (hs : honest p (diff S)) (hk : k ∈ S) (hl : l ∈ S) :
    (𝔼 x : Grid p d, phase k x * conj (phase l x)) = if k = l then (1 : ℂ) else 0 := by
  simp only [phase,char_orthogonal,red_inj hs hk hl]

#print axioms char_sum
#print axioms char_orthogonal
#print axioms phase_orthogonal
end Cyclic.Sharp
