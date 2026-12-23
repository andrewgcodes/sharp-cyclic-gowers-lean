import NetworkDilationCubes
import ShortLift

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Network.Dilation
open Counting
open Cube (values defects len pr)
set_option autoImplicit false

variable {H G V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup G] [AddCommGroup V]
variable {d k r n m T p e : ℕ} {B : ℚ}

variable [Module ℚ V] {j c a : ℕ}

omit [Module ℚ V] in
/-- Extend the common box from a dense subset of each retained row by
covering with translated differences. -/
theorem cover_row (f : H → V) (hdef : (defects f).card ≤ a)
    (P : Fin k → V) (S : Finset H) (hs : Fintype.card H ≤ T*S.card)
    (hf : ∀ x ∈ S, Word m P (f x)) :
    ∃ (v : H → Vec k) (u : H → V),
      (∀ x, Small (m+m) (v x)) ∧ cnt u ≤ T*(a*a) ∧ ∀ x, f x = ev P (v x) + u x := by
  have hc : ((univ + S).card:ℝ) ≤ (T:ℝ)*S.card := by
    exact_mod_cast (card_le_univ _).trans hs
  obtain ⟨U,_,hu,h⟩ := ruzsa_covering_add (card_pos.mp (dense_pos hs)) hc
  let Z := U.image f + (defects f - defects f)
  have hz : Z.card ≤ T*(a*a) := card_add_le.trans (Nat.mul_le_mul
    (card_image_le.trans (Nat.cast_le.mp hu)) (card_sub_le.trans (Nat.mul_le_mul hdef hdef)))
  have e (x : H) : ∃ b : Vec k, ∃ t ∈ Z, Small (m+m) b ∧ f x = ev P b + t := by
    obtain ⟨s,h₁,y,hy,he⟩ := mem_add.mp (h (mem_univ x))
    obtain ⟨i,hi,l,hl,rfl⟩ := mem_sub.mp hy
    have eq : x+l = s+i := by rw [← he]; abel
    obtain ⟨b,hb,eb⟩ := (hf i hi).add (hf l hl).neg
    refine ⟨b,_,add_mem_add (mem_image_of_mem f h₁)
      (sub_mem_sub (Cube.defect_mem f x l) (Cube.defect_mem f s i)),hb,?_⟩
    rw [← eb,Cube.defect,Cube.defect,eq]
    abel
  choose v u h₁ h₂ h₃ using e
  exact ⟨v,u,h₂,(card_values _ Z h₁).trans hz,h₃⟩

def cubeTags (n c : ℕ) := 2^(rowLoss n c) * ((2^n*2^n)*(2^n*2^n))
def cubeSide (n j c : ℕ) := 2^(cubeRank n j c) + 2^(cubeRank n j c)

lemma read_eval (P : Fin k → V) (v : Vec k) :
    ev P v = Fintype.linearCombination ℚ P (rat v) := by
  rw [Fintype.linearCombination_apply]
  simp only [rat,Int.cast_smul_eq_zsmul,ev]

theorem large_rows (hex : ExactDilation c) (hn : 2 ≤ n) (q : H → V)
    (hq : cnt (Cube.delta q) ≤ 2^n) (j : ℕ) :
    ∃ k ≤ cubeRank n j c, ∃ (P : Read k V) (S : Finset H),
      Fintype.card H ≤ 2^(rowLoss n c)*S.card ∧
      ∀ x ∈ S, ∃ (v : H → Vec k) (u : H → V),
        (∀ y, Small (cubeSide n j c) (v y)) ∧ cnt u ≤ cubeTags n c ∧
        ∀ y, dil (2^j) (row q x) y = P (rat (v y)) + u y := by
  obtain ⟨k,hk,P,A,hA,he⟩ := hex H V q n j hn hq
  let R := fun x y => (x,y) ∈ A
  have ha : size H * size H ≤ ((2^((n*12)*c):ℕ):ℝ) *
      num (fun t : H × H => R t.1 t.2) := by
    have e : num (fun t : H × H => R t.1 t.2) = (A.card:ℝ) := by
      unfold num
      congr 2
      ext
      simp [R]
    rw [e,← size_prod]
    unfold size
    exact_mod_cast hA
  obtain ⟨S,hs,hr⟩ := dense_rows R (by positivity) ha
  refine ⟨k,hk,Fintype.linearCombination ℚ P,S,?_,?_⟩
  · rw [rowLoss,pow_succ']
    exact hs
  · intro x hx
    have h₀ : Fintype.card H ≤ 2^(rowLoss n c)*(univ.filter (R x)).card := by
      have hh := hr x hx
      unfold size num at hh
      rw [rowLoss,pow_succ']
      norm_cast at hh
      convert hh using 3
      congr 1
    obtain ⟨v,u,hv,hu,h⟩ := cover_row _ (C_defects q hq x (2^j)) P _ h₀
      (fun y hy => he (x,y) (mem_filter.mp hy).2)
    exact ⟨v,u,hv,hu,fun y => (h y).trans (by rw [read_eval])⟩

def liftRank (n : ℕ) := n^700000
def liftSize (n : ℕ) := 2^(n^5000000)
def liftTags (n : ℕ) := 2^(2000000*n)

theorem row_lift (hn : 2 ≤ n) (hp : Nat.Prime p) (hlarge : 2^(n^50) < p)
    (hann : ∀ x : H, p^e • x = 0) (f : H → V) (hf : (defects f).card ≤ 2^n) :
    ∃ (z : H → Q (liftRank n)) (A : Read (liftRank n) V) (χ : H →+ Tor (liftRank n))
      (t : H → V), (∀ x, Bound (liftSize n) (z x)) ∧ (∀ x, res _ (z x) = χ x) ∧
      cnt t ≤ liftTags n ∧ ∀ x, f x = A (z x) + t x := by
  have h : len (defects f) ≤ (2:ℝ)^n := by unfold Cube.len; exact_mod_cast hf
  obtain ⟨z,A,t,_,hz,hi,_,ht,_,he⟩ := Short.Lift.linear_lifts_padded hn hp hlarge hann f h
  refine ⟨z,A,Short.Lift.reduce z hi,t,?_,fun _ => rfl,cnt_pow.mpr ht,he⟩
  intro x
  unfold liftSize
  push_cast
  exact hz _

#print axioms large_rows
#print axioms row_lift

end Cyclic.Network.Dilation
end
