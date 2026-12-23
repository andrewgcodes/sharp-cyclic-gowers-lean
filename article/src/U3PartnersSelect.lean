import U3PartnersQuartic
import U3GowersBSG
import U3DenomDefs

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

open Cube (len_mono len_nonneg len_pos)

def width (a : ℕ) := 6*a+1
def bsgCost (a : ℕ) := 20*(7*width a)+52
def freqCost (a : ℕ) := bsgCost a + width a + 2*a
def retain (a b : ℕ) := width a + bsgCost a + b + width a

def Selection (a b : ℕ) (θ : ℕ → ℕ) : Prop :=
  ∀ {n p : ℕ} [NeZero p], 2 ≤ n → p.Prime → θ n < p →
    ∀ S : Finset (ZMod p), S.Nonempty → len (S+S) ≤ 2^(a*n)*len S →
      len S ≤ 2^(a*n^2) → ∃ d ≤ b*n, ∃ γ : Fin d → ZMod p, ∃ T ⊆ S,
        len S/2^(b*n) ≤ len T ∧ ∀ x ∈ T, InBox (b*n) γ x

lemma obtain_selection (h : Denom.FrequencyTheorem) (a : ℕ) :
    ∃ b θ, Selection a b θ := h a

lemma weighted_retention {β x y z w A B C : ℝ}
    (hβ : 0 < β) (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (h₁ : 1 ≤ A*(x*β)) (h₂ : x/B ≤ y) (h₃ : y/C ≤ z) (h₄ : z*β^2 ≤ A*w) :
    β ≤ (A*B*C*A)*w := by
  have hxy := (div_le_iff₀ hb).mp h₂
  have hyz := (div_le_iff₀ hc).mp h₃
  calc
    _ ≤ A*(x*β)*β := le_mul_of_one_le_left hβ.le h₁
    _ = A*β^2*x := by ring
    _ ≤ A*β^2*((z*C)*B) := mul_le_mul_of_nonneg_left
      (hxy.trans (mul_le_mul_of_nonneg_right hyz hb.le)) (by positivity)
    _ = A*B*C*(z*β^2) := by ring
    _ ≤ A*B*C*(A*w) := mul_le_mul_of_nonneg_left h₄ (by positivity)
    _ = _ := by ring

omit [NeZero p] in
lemma difference_cost (hn : 2 ≤ n) (he : E.Nonempty)
    (h : len (E+E) ≤ ((2:ℝ)^(a*n))^3*len E) :
    len (E-E) ≤ (2^(width a*n)/2)*len E := by
  have hh := plun he h 1 1
  rw [one_smul,← pow_mul,← pow_mul] at hh
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (len_nonneg _))
  rw [le_div_iff₀ (by norm_num),← pow_succ]
  exact pow_le_pow_right₀ (by norm_num)
    (by unfold width; rw [add_mul,one_mul]; nlinarith)

omit [NeZero p] in
lemma count_freq (hβ : 1 ≤ mass E * 2^((2*a)*n^2))
    (hu : len S * mass E ≤ 2^(width a*n)) : len S ≤ 2^(freqCost a*n^2) := by
  have h : width a*n + 2*a*n^2 ≤ freqCost a*n^2 := by
    rw [freqCost,add_mul,add_mul]
    have h' := Nat.mul_le_mul_left (width a) (Nat.le_self_pow (by decide : 2 ≠ 0) n)
    omega
  apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h)
  rw [pow_add]
  apply (le_mul_of_one_le_right (len_nonneg S) hβ).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hu (by positivity)

theorem selected {θ : ℕ → ℕ} (hfreq : Selection (freqCost a) b θ)
    (hn : 2 ≤ n) (hp : p.Prime) (ht : θ n < p) (he : E.Nonempty)
    (hβ : 1 ≤ mass E * 2^((2*a)*n^2))
    (hd : len (E+E) ≤ ((2:ℝ)^(a*n))^3*len E) :
    ∃ d ≤ b*n, ∃ γ : Fin d → ZMod p, ∃ T : Finset (ZMod p),
      (∀ x ∈ T, InBox (b*n) γ x) ∧ mass E ≤ 2^(retain a b*n) * weight E T := by
  let J := (2:ℝ)^(width a*n)/2
  have hJ : 0 < J := by unfold J; positivity
  have hj : 2*J = (2:ℝ)^(width a*n) := by unfold J; ring
  have hcost := difference_cost hn he hd
  obtain ⟨hs,h₁,hu⟩ := large_size he hJ hcost
  have he' := spectral_energy he hJ hcost
  rw [hj,← pow_mul,show width a*n*7 = 7*width a*n by ring] at he'
  rw [hj] at h₁ hu
  have hw : 1 ≤ 7*width a := by unfold width; omega
  obtain ⟨S,hS,h₂,hS'⟩ := Analytic.bsg hs hn hw he'
  change len (large E J)/2^(bsgCost a*n) ≤ len S at h₂
  have hspos := (div_pos (len_pos hs) (by positivity : (0:ℝ)<2^(bsgCost a*n))).trans_le h₂
  have hsne : S.Nonempty := card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp hspos)
  have hsD : len (S+S) ≤ 2^(freqCost a*n)*len S :=
    hS'.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (show bsgCost a ≤ freqCost a by
        unfold freqCost; omega))) (len_nonneg _))
  obtain ⟨d,hd',γ,T,hT,h₃,hbox⟩ :=
    hfreq hn hp ht S hsne hsD ((len_mono hS).trans (count_freq hβ hu))
  have h₄ := weight_lower (hT.trans hS)
  rw [hj] at h₄
  refine ⟨d,hd',γ,T,hbox,?_⟩
  rw [retain,add_mul,add_mul,add_mul,pow_add,pow_add,pow_add]
  exact weighted_retention (mass_pos he) (by positivity) (by positivity) (by positivity)
    h₁ h₂ h₃ h₄

#print axioms selected

end Cyclic.U3.Predict
end
