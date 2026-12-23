import OrdersShearPriced

/-! Two independent guards give a single common guard
on their product. If either lift changes branch, the
corresponding factor bounds the whole starting weight. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)
open Gowers
variable {s : ℕ} {B : ℝ} {a b : ℂ} {X Y : Vec r} {U V : Vec s}
open NearFour (AffineLift)
variable {N : ℕ} {u : ZMod N → Vec r} {v : ZMod N → Vec s}
open NearFour.Exact (Stable)
open scoped ComplexConjugate
variable {w : ZMod N → ℂ} {m l : ℕ}


lemma PairGuard.conjugate (h : PairGuard B X Y U V a b) :
    PairGuard B X Y U V (conj a) (conj b) := by
  obtain ⟨ha,hb,he⟩ := h
  refine ⟨by rwa [Complex.norm_conj],by rwa [Complex.norm_conj],?_⟩
  intro z z' hz hz'
  rw [← map_sub,Complex.norm_conj,Complex.norm_conj]
  exact he z z' hz hz'

lemma weight_difference (a b c d : ℂ) (ha : ‖a‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
    ‖conj b*d - conj a*c‖ ≤ ‖b-a‖ + ‖d-c‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (conj a*d) _).trans ?_
  rw [← sub_mul,← mul_sub,norm_mul,norm_mul,← map_sub,Complex.norm_conj,Complex.norm_conj]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hd)
    (mul_le_of_le_one_left (norm_nonneg _) ha)

theorem multiply_guards (hB : 0 ≤ B) {g : ZMod N → ℂ}
    (hf : Stable B u w) (hg : Stable B v g) (x y x' y' : ZMod N) :
    PairGuard (2*B) (u x) (u y) (v x') (v y')
      (conj (w x)*g x') (conj (w y)*g y') := by
  have hw := hf.2.2.1
  have hv := hg.2.2.1
  have hd (s t) : ‖conj (w s)*g t‖ ≤ 1 := by
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_one₀ (hw s) (norm_nonneg _) (hv t)
  refine ⟨hd _ _,hd _ _,?_⟩
  intro z z' hz hz'
  obtain ⟨h₁,h₂⟩ := hf.2.2.2 x y z hz
  obtain ⟨h₃,h₄⟩ := hg.2.2.2 x' y' z' hz'
  have hl := mul_le_mul_of_nonneg_left (le_max_left ‖z‖ ‖z'‖) hB
  have hr := mul_le_mul_of_nonneg_left (le_max_right ‖z‖ ‖z'‖) hB
  have hp := mul_nonneg hB ((norm_nonneg z).trans (le_max_left ‖z‖ ‖z'‖))
  rw [mul_assoc,two_mul]
  refine ⟨(weight_difference _ _ _ _ (hw x) (hv y')).trans
    (add_le_add (h₁.trans hl) (h₃.trans hr)),?_⟩
  rw [norm_mul,Complex.norm_conj]
  rcases h₂ with he|he
  · rcases h₄ with he'|he'
    · exact Or.inl ⟨he,he'⟩
    exact Or.inr ((mul_le_of_le_one_left (norm_nonneg _) (hw x)).trans
      ((he'.trans hr).trans (le_add_of_nonneg_left hp)))
  exact Or.inr ((mul_le_of_le_one_right (norm_nonneg _) (hv x')).trans
    ((he.trans hl).trans (le_add_of_nonneg_right hp)))

#print axioms PairGuard.conjugate
#print axioms weight_difference
#print axioms multiply_guards

end Cyclic.Orders.Joint.Shear
end
