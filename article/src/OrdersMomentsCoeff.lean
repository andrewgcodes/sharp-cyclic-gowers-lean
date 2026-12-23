import OrdersMomentsBoolean
import Mathlib.Data.Nat.Choose.Multinomial

/-! Homogeneous arrays in the ordinary monomial basis. Index α means
X^(e-∑α) ∏ H_i^(α i). The split at i uses b copies of the second increment.
Clearing factorials integralizes the normalized coefficient without division. -/
noncomputable section
namespace Cyclic.Orders.Moments
open Finset Cube
open scoped Classical BigOperators
set_option autoImplicit false

abbrev Multi (k : ℕ) := Fin k → ℕ
variable {k e : ℕ} {A : Type} [AddCommGroup A]

def degree (α : Multi k) := ∑ i, α i

def mass (e : ℕ) (α : Multi k) :=
  (e-degree α).factorial * ∏ j, (α j).factorial

def multi (e : ℕ) (α : Multi k) :=
  e.choose (degree α) * Nat.multinomial univ α

def normCoeff (e : ℕ) (a : Multi k → A) (α : Multi k) := mass e α • a α

def splitCoeff (e : ℕ) (i : Fin k) (a l r : Multi k → A) : Prop :=
  ∀ α, degree α ≤ e → ∀ b, b ≤ α i →
    (α i).choose b • a α = (if b = 0 then l α else 0) +
      (e - degree (Function.update α i b)).choose (α i - b) • r (Function.update α i b)

lemma multi_mass {α : Multi k} (h : degree α ≤ e) :
    multi e α * mass e α = e.factorial := by
  have he : (∏ i, (α i).factorial) * Nat.multinomial univ α = (degree α).factorial :=
    Nat.multinomial_spec _ _
  calc
    _ = e.choose (degree α) * ((∏ i, (α i).factorial) * Nat.multinomial univ α) *
        (e-degree α).factorial := by unfold multi mass; ring
    _ = _ := by rw [he,Nat.choose_mul_factorial_mul_factorial h]

lemma mass_le {α : Multi k} (h : degree α ≤ e) : mass e α ≤ e.factorial := by
  have hp : 0 < multi e α := Nat.pos_of_ne_zero fun he => by
    have h₁ := multi_mass h
    rw [he,zero_mul] at h₁
    exact (Nat.factorial_pos e).ne h₁
  exact (Nat.le_mul_of_pos_left _ hp).trans_eq (multi_mass h)

lemma recover_coeff {α : Multi k} (h : degree α ≤ e) (a : Multi k → A) :
    multi e α • normCoeff e a α = e.factorial • a α := by
  rw [normCoeff,smul_smul,multi_mass h]

lemma degree_at (α : Multi k) (i : Fin k) : α i ≤ degree α :=
  single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)

lemma degree_update (α : Multi k) (i : Fin k) (b : ℕ) :
    degree (Function.update α i b) + α i = degree α + b := by
  have h : (∑ j ∈ univ.erase i, Function.update α i b j) = ∑ j ∈ univ.erase i, α j := by
    exact sum_congr rfl fun _ hj => Function.update_of_ne (mem_erase.mp hj).1 _ _
  unfold degree
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add univ α (mem_univ i),h,
    Function.update_self]
  omega

def splitMass (e : ℕ) (α : Multi k) (i : Fin k) (b : ℕ) :=
  (e-degree α).factorial * b.factorial * (α i - b).factorial *
    ∏ j ∈ univ.erase i, (α j).factorial

lemma split_left {α : Multi k} (e : ℕ) {i : Fin k} {b : ℕ} (hb : b ≤ α i) :
    splitMass e α i b * (α i).choose b = mass e α := by
  unfold splitMass mass
  rw [← prod_erase_mul _ _ (mem_univ i),← Nat.choose_mul_factorial_mul_factorial hb]
  ring

lemma split_right {α : Multi k} {i : Fin k} {b : ℕ} (h : degree α ≤ e) (hb : b ≤ α i) :
    splitMass e α i b * (e - degree (Function.update α i b)).choose (α i - b) =
      mass e (Function.update α i b) := by
  have hd := degree_update α i b
  have hm : α i - b ≤ e - degree (Function.update α i b) := by omega
  have he : e - degree (Function.update α i b) - (α i - b) = e - degree α := by omega
  have hu : (∏ j ∈ univ.erase i, (Function.update α i b j).factorial) =
      ∏ j ∈ univ.erase i, (α j).factorial := by
    exact prod_congr rfl fun _ hj => congrArg _ (Function.update_of_ne (mem_erase.mp hj).1 _ _)
  unfold splitMass mass
  rw [← prod_erase_mul _ _ (mem_univ i),hu,Function.update_self,
    ← Nat.choose_mul_factorial_mul_factorial hm,he]
  ring

theorem normalize_split {i : Fin k} {a l r : Multi k → A} (hs : splitCoeff e i a l r)
    {α : Multi k} (h : degree α ≤ e) {b : ℕ} (hb : b ≤ α i) :
    normCoeff e a α = (if b = 0 then normCoeff e l α else 0) +
      normCoeff e r (Function.update α i b) := by
  have he := congrArg (splitMass e α i b • ·) (hs α h b hb)
  rw [smul_smul,split_left e hb,smul_add,smul_smul,split_right h hb] at he
  by_cases h₀ : b = 0
  · subst b
    have ht : splitMass e α i 0 = mass e α := by
      simpa using split_left e (i := i) (Nat.zero_le (α i))
    rw [ht] at he
    exact he
  · simpa only [if_neg h₀,smul_zero,normCoeff] using he

#print axioms normalize_split
end Cyclic.Orders.Moments
end
