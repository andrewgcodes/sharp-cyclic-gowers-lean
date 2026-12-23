import OrdersDefs

/-! Ordered pairs and triples. Diagonals will always have zero deficit.
On distinct triples all three oriented edges make the same contribution
after summation, even if the edge array is asymmetric. -/
noncomputable section
namespace Cyclic.Orders
open Sharp Finset
open scoped Classical BigOperators
set_option autoImplicit false

namespace Charge
variable {I : Type} [Fintype I] {d m n : ℕ}

def pairs (f : I → I → ℝ) := ∑ a, ∑ b, f a b
def triples (f : I → I → I → ℝ) := ∑ a, ∑ b, ∑ c, f a b c

def sides (f : I → I → I → ℝ) (a b c : I) := f a b c + f a c b + f b c a

def clearEnds (f : I → I → I → ℝ) (a b c : I) :=
  if c = a ∨ c = b then 0 else f a b c

def size (I : Type) [Fintype I] : ℝ := Fintype.card I
def price (I : Type) [Fintype I] : ℝ := 19 / (30 * (size I - 2))

lemma price_pos (hn : 10 ≤ size I) : 0 < price I :=
  div_pos (by norm_num) (by linarith)

lemma price_eq (hn : 10 ≤ size I) : price I * (size I - 2) = 19/30 := by
  unfold price
  have h : size I - 2 ≠ 0 := by linarith
  field_simp

lemma triples_mono {f g : I → I → I → ℝ} (h : ∀ a b c, f a b c ≤ g a b c) :
    triples f ≤ triples g :=
  sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ => h a b c

lemma triples_scale (k : ℝ) (f : I → I → I → ℝ) :
    triples (fun a b c => k * f a b c) = k * triples f := by
  simp only [triples,mul_sum]

lemma triples_sides (f : I → I → I → ℝ) :
    triples (sides f) = 3 * triples f := by
  have h₁ : (∑ a, ∑ b, ∑ c, f a c b) = triples f := by
    exact sum_congr rfl fun a _ => sum_comm
  have h₂ : (∑ a, ∑ b, ∑ c, f b c a) = triples f := by
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_comm
  change (∑ a, ∑ b, ∑ c, (f a b c + f a c b + f b c a)) = _
  simp only [sum_add_distrib,h₁,h₂]
  unfold triples
  ring

lemma clear_sum (f : I → I → I → ℝ) {a b : I} (h : a ≠ b) :
    ∑ c, clearEnds f a b c = (∑ c, f a b c) - f a b a - f a b b := by
  have he (c : I) : clearEnds f a b c =
      f a b c - (if c = a then f a b a else 0) - (if c = b then f a b b else 0) := by
    by_cases ha : c = a
    · subst c; simp [clearEnds,h]
    by_cases hb : c = b
    · subst c; simp [clearEnds,ha]
    simp [clearEnds,ha,hb]
  simp only [he,sum_sub_distrib,Finset.sum_ite_eq',mem_univ,if_true]

lemma clear_const (f : I → I → ℝ) (h : ∀ a, f a a = 0) :
    triples (clearEnds (fun a b _ => f a b)) = (size I - 2) * pairs f := by
  simp only [triples,pairs,mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  by_cases hab : a = b
  · subst b; simp [clearEnds,h]
  rw [clear_sum _ hab,sum_const,card_univ,nsmul_eq_mul,size]
  ring

omit [Fintype I] in
lemma sides_off (f : I → I → I → ℝ) (h : ∀ a b, f a a b = 0)
    {a b c : I} (hrep : a = b ∨ a = c ∨ b = c) : sides (clearEnds f) a b c = 0 := by
  rcases hrep with rfl|rfl|rfl <;> simp [sides,clearEnds,h]

omit [Fintype I] in
lemma sides_on (f : I → I → I → ℝ) {a b c : I} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    sides (clearEnds f) a b c = sides f a b c := by
  simp [sides,clearEnds,hab,hac,hbc,Ne.symm hab,Ne.symm hac,Ne.symm hbc]

theorem aggregate (f : I → I → ℝ) (g : I → I → I → ℝ)
    (hf : ∀ a, f a a = 0) (hg : ∀ a b c, a = b ∨ a = c ∨ b = c → g a b c = 0)
    (h : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      2 * g a b c ≤ f a b + f a c + f b c) :
    2 * triples g ≤ 3 * ((size I - 2) * pairs f) := by
  let B := fun a b (_ : I) => f a b
  rw [← triples_scale,← clear_const f hf,← triples_sides]
  apply triples_mono
  intro a b c
  by_cases hrep : a = b ∨ a = c ∨ b = c
  · rw [hg _ _ _ hrep,sides_off B (fun a _ => hf a) hrep,mul_zero]
  push Not at hrep
  rw [sides_on B hrep.1 hrep.2.1 hrep.2.2]
  exact h a b c hrep.1 hrep.2.1 hrep.2.2

#print axioms aggregate
end Charge
end Cyclic.Orders
end
