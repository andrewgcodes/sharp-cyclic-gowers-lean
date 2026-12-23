import OrdersDenomExactFourLines
import OrdersDenomExactFourRemainder
import OrdersShortExactFour

/-! First reduce by the lattice of actual short periods. Line ranks
come from the exact real Freiman lift theorem on sections, after
using the ambient scalar labels to annihilate every square discrepancy. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Sharp (eps)
open Cube (pr)
open scoped Classical
set_option autoImplicit false

def Normalize : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t →
    ∀ {p : ℕ} [Fact (Nat.Prime p)] (D : ZMod p × ZMod p → Prop) (q : ZMod p → ZMod p → ℝ),
      eps (A*t^8) ≤ pr D → Separate D q →
    ∀ {r s d : ℕ} (Z : ZMod p → Vec r) (Y : ZMod p → Vec s) (U : Fin d → ℝ)
      (P : BiAffine r s) (Q : Fin d → BiAffine r s),
      Lifts (A*t^8) Z → Lifts (A*t^8) Y → d ≤ A*t^9 → Represents (A*t^8) D q Z Y U P Q →
      ∃ S : ZMod p × ZMod p → Prop, (∀ u, S u → D u) ∧
      ∃ (l : ℕ) (V : Vec l) (R : Fin l → BiAffine r s) (f : ZMod p → ZMod p → Vec l),
        Normal C t S Z Y R f ∧ Component C t S (fun a x => q a x - ∑ i, V i * f a x i) Z Y

open Periods in
theorem normalize : Normalize := by
  intro A hA
  obtain ⟨B,_,hb⟩ := frames seysen A hA
  obtain ⟨G,hG,hg⟩ := Thin.both_axes
  let C := G*(9*A) + (B+2*A+1)
  have hc : B+2*A+1 ≤ C := Nat.le_add_left _ _
  have hc' : A ≤ C := by omega
  have hC : 1 ≤ C := by omega
  refine ⟨C,hC,?_⟩
  intro t ht p hp D q hD hq r s d Z Y U P Q hz hy hd he
  have hn : 2 ≤ A*t^8 := (ht.trans (le_self_pow₀ (by omega) (by decide))).trans
    (Nat.le_mul_of_pos_left _ hA)
  have hbudget : G*(9*(A*t^8)) ≤ C*t^8 := by
    rw [← Nat.mul_assoc 9 A,← Nat.mul_assoc G]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  obtain ⟨D₀,h₀,hρ,hZ,hY⟩ := Thin.visible hn hD hz hy
  obtain ⟨l,⟨F⟩⟩ := hb t ht hd U
  unfold Represents at he
  choose! v hv hqv hval using he
  have hs : Separate D₀ q :=
    ⟨fun a _ _ _ _ hi hj hk hl => hq.1 a _ _ _ _ (h₀ _ hi) (h₀ _ hj) (h₀ _ hk) (h₀ _ hl),
     fun x _ _ _ _ hi hj hk hl => hq.2 x _ _ _ _ (h₀ _ hi) (h₀ _ hj) (h₀ _ hk) (h₀ _ hl)⟩
  have hval' (a x) (h : D (a,x)) : q a x = P.eval (Z a) (Y x) + dot U (v a x) := by
    rw [dot_apply]; exact hval a x h
  have hv' (a x) (h : D (a,x)) : ‖v a x‖ ≤ (2:ℝ)^(A*t^8) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => by
      rw [Real.norm_eq_abs]; exact hv a x h i
  have hsep := separate F P Q hs hZ hY (v := v)
    (fun a x h => hv a x (h₀ _ h)) (fun a x h => hqv a x (h₀ _ h))
    (fun a x h => hval' a x (h₀ _ h))
  let f := ordinary t F v
  obtain ⟨S,hS,hden,hrow,hcol⟩ := hg (9*(A*t^8)) (by omega) D₀ f hρ
    (ordinary_separate F t hsep)
  have hsub : ∀ u, S u → D u := fun u hu => h₀ u (hS u hu)
  let J := (exceptional t F)ᶜ
  refine ⟨S,hsub,J.card,subsetVec J F.weight,fun i => forms F Q (idx J i),f,?_,?_⟩
  · refine ⟨(eps_le hbudget).trans hden,hz.mono (Nat.mul_le_mul_right _ hc'),
      hy.mono (Nat.mul_le_mul_right _ hc'),?_,?_,?_,?_,?_,?_,?_⟩
    · have hj : J.card ≤ l := by simpa only [Fintype.card_fin] using Finset.card_le_univ J
      exact hj.trans (F.size.trans (hd.trans (Nat.mul_le_mul_right _ hc')))
    · intro a x h i
      exact (ordinary_bound F t (hv' a x (hsub _ h)) i).trans
        (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left _ hC))
    · intro a x h i
      exact forms_congr F Q (hqv a x (hsub _ h)) (idx J i)
    · exact fun a => (hrow a).restrict (fun _ h => h) hbudget
    · exact fun x => (hcol x).restrict (fun _ h => h) hbudget
    · have hl (a) (h : ∃ x, S (a,x)) : ∃ x, D₀ (a,x) := ⟨_,hS _ h.choose_spec⟩
      exact fun _ _ _ _ h₁ h₂ h₃ h₄ => hZ _ _ _ _ (hl _ h₁) (hl _ h₂) (hl _ h₃) (hl _ h₄)
    · have hr (x) (h : ∃ a, S (a,x)) : ∃ a, D₀ (a,x) := ⟨_,hS _ h.choose_spec⟩
      exact fun _ _ _ _ h₁ h₂ h₃ h₄ => hY _ _ _ _ (hr _ h₁) (hr _ h₂) (hr _ h₃) (hr _ h₄)
  · simpa only [dot_apply] using residual (q := q) (D := S) (Z := Z) (Y := Y) (v := v)
      ht hd hc F P Q (fun a x h => hv' a x (hsub _ h)) (fun a x h => hqv a x (hsub _ h))
      (fun a x h => hval' a x (hsub _ h))

#print axioms normalize
end Cyclic.Orders.NearFour.Exact
end
