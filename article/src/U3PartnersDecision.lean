import U3PartnersPositive

noncomputable section
open Finset
open scoped Classical Pointwise BigOperators ComplexConjugate
namespace Cyclic.U3.Predict
open Cube (len)
open Cyclic.Gowers (chi spectrum autocorrR hat)
set_option autoImplicit false
variable {n a b c d k p : ℕ} [NeZero p] {D E S T : Finset (ZMod p)}
  {V : Type} [AddCommGroup V] [DecidableEq V] {f : ZMod p → V}
  {γ : Fin d → ZMod p} {r : ℝ}

variable {R A : Finset V} {v₀ : V} {w : ZMod p → ℝ}

def guess (A : Finset V) (v₀ y : V) := if y ∈ A then y else v₀

def chance (R A : Finset V) (v₀ y v : V) :=
  𝔼 r ∈ R, if guess A v₀ (y+r) = v then (1:ℝ) else 0

def decideAt (w : ZMod p → ℝ) (R A : Finset V) (v₀ : V)
    (f : ZMod p → V) (x : ZMod p) (v : V) :=
  𝔼 y, w (x-y) * chance R A v₀ (f y) v

lemma chance_nn (R A : Finset V) (v₀ y v : V) : 0 ≤ chance R A v₀ y v :=
  expect_nonneg fun _ _ => by split <;> norm_num

lemma chance_total (hr : R.Nonempty) (hv : v₀ ∈ A) (y : V) :
    ∑ v ∈ A, chance R A v₀ y v = 1 := by
  have hm (r) : guess A v₀ (y+r) ∈ A := by unfold guess; split <;> assumption
  simp only [chance,← expect_sum_comm,sum_ite_eq,if_pos (hm _)]
  exact expect_const hr _

lemma chance_useful {v y : V} (hv : v ∈ A) (hr : v-y ∈ R) :
    1 ≤ len R * chance R A v₀ y v := by
  let g := fun r => if guess A v₀ (y+r) = v then (1:ℝ) else 0
  have h := single_le_sum (s := R) (f := g) (fun _ _ => by unfold g; split <;> norm_num) hr
  have he : g (v-y) = 1 := by simp [g,guess,hv]
  rw [he] at h
  have hp := Cube.len_pos (show R.Nonempty from ⟨_,hr⟩)
  unfold len at hp
  rw [chance,expect_eq_sum_div_card,len,mul_div_cancel₀ _ hp.ne']
  exact h

lemma decision_nn (hw : ∀ x, 0 ≤ w x) (R A : Finset V) (v₀ : V) (f : ZMod p → V)
    (x : ZMod p) (v : V) : 0 ≤ decideAt w R A v₀ f x v :=
  expect_nonneg fun _ _ => mul_nonneg (hw _) (chance_nn _ _ _ _ _)

lemma decision_total (hu : (𝔼 t, w t) = 1) (hr : R.Nonempty) (hv : v₀ ∈ A)
    (f : ZMod p → V) (x : ZMod p) :
    ∑ v ∈ A, decideAt w R A v₀ f x v = 1 := by
  simp only [decideAt,← expect_sum_comm,← mul_sum,chance_total hr hv,mul_one,mean_sub,hu]

lemma decision_lip {L : ℝ} (hl : Smooth γ L w)
    (hr : R.Nonempty) (hv : v₀ ∈ A) (f : ZMod p → V) (x y : ZMod p) :
    ∑ v ∈ A, |decideAt w R A v₀ f x v - decideAt w R A v₀ f y v| ≤
      L * radius γ (x-y) := by
  simp only [decideAt,← expect_sub_distrib,← sub_mul]
  apply (sum_le_sum (fun v _ => abs_expect_le _ _)).trans
  simp only [abs_mul,abs_of_nonneg (chance_nn _ _ _ _ _),← expect_sum_comm,← mul_sum,
    chance_total hr hv,mul_one]
  exact hl _ _

lemma useful_average (D E : Finset (ZMod p)) (w : ZMod p → ℝ) :
    usefulMass D E w =
    𝔼 x, 𝔼 y, ind D y * ind D x * ind (E-E) (x-y) * w (x-y) := by
  rw [usefulMass,expect_comm univ univ
    (fun x y => ind D y * ind D x * ind (E-E) (x-y) * w (x-y))]
  simp only [autocorrR,expect_mul]
  rw [expect_comm]
  apply expect_congr rfl
  intro y _
  apply Fintype.expect_equiv (Equiv.addLeft y)
  intro t
  simp

theorem decision_lower (hw : ∀ x, 0 ≤ w x)
    (h : ∀ x ∈ D, ∀ y ∈ D, x-y ∈ E-E → f x-f y ∈ R) (v₀ : V) :
    usefulMass D E w ≤ len R *
      𝔼 x, if x ∈ D then decideAt w R (D.image f) v₀ f x (f x) else 0 := by
  rw [useful_average,mul_expect]
  apply expect_le_expect
  intro x _
  by_cases hx : x ∈ D
  · rw [if_pos hx,decideAt,mul_expect]
    apply expect_le_expect
    intro y _
    have hnn := mul_nonneg (Cube.len_nonneg R) (mul_nonneg (hw (x-y))
      (chance_nn R (D.image f) v₀ (f y) (f x)))
    by_cases hy : y ∈ D
    · by_cases hu : x-y ∈ E-E
      · simp only [ind,if_pos hx,if_pos hy,if_pos hu,one_mul]
        have hv := chance_useful (v₀ := v₀) (mem_image_of_mem f hx) (h x hx y hy hu)
        rw [mul_left_comm]
        exact le_mul_of_one_le_right (hw _) hv
      · simpa [ind,hu] using hnn
    · simpa [ind,hy] using hnn
  · simp [ind,hx]

#print axioms decision_lip
#print axioms decision_lower

end Cyclic.U3.Predict
end
