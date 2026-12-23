import OrdersTallWidths
import OrdersDenomExactFourNormalize

/-! Use one period frame for the full vector
output. Keep its complete line restrictions and the normal
system on its moderate coordinates. -/
noncomputable section
namespace Cyclic.Orders.Joint.Fraction
open Finset Module
open NearFour (Vec Lifts Freiman Separate BiAffine)
open NearFour.Exact
open NearFour.Exact.Periods (dot Frame)
open NearFour.Exact.KernelGrid (cast cast_integral cast_surj)
open Sharp (eps)
open Coord (integral)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
open Tall (labelExp wordExp entropyExp)
variable [Tall.Scale]
variable {d r s p l n m B A t : ℕ} {U : Vec d}


open NearFour.Exact.Periods

set_option maxHeartbeats 1900000 in
theorem vector_frame (A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t →
    ∀ {p : ℕ} [Fact (Nat.Prime p)] {r s d m : ℕ}
      (D : ZMod p × ZMod p → Prop) (Z : ZMod p → Vec r) (Y : ZMod p → Vec s)
      (Q : Fin d → BiAffine r s) (v : ZMod p → ZMod p → Vec d) (L : Vec d →ₗ[ℝ] Vec m),
      eps (A*t^labelExp) ≤ pr D → Separate D (fun a x => L (v a x)) →
      Lifts (A*t^labelExp) Z → Lifts (A*t^labelExp) Y → d ≤ A*t^wordExp →
      (∀ x, integral x → integral (L x)) →
      (∀ a x, D (a,x) → ∀ i, |v a x i| ≤ (2:ℝ)^(A*t^labelExp)) →
      (∀ a x, D (a,x) → ∀ i, ∃ z : ℤ, v a x i - (Q i).eval (Z a) (Y x) = z) →
      ∃ S, (∀ u, S u → D u) ∧ ∃ B, B+2*A+1 ≤ C ∧
        ∃ (l : ℕ) (U : Vec d) (F : Frame (A*t^labelExp) (B*t^entropyExp) U l)
          (R : Vec l →ₗ[ℝ] Vec m), (∀ x, R (F.axis x) = L x) ∧
          Separate S (fun a x => F.axis (v a x)) ∧
          Tall.Normal C t S Z Y (fun i => forms F Q (idx (Tall.exceptional t F)ᶜ i)) (Tall.ordinary t F v) := by
  obtain ⟨B,_,hb⟩ := Tall.frames A hA
  obtain ⟨G,hG,hg⟩ := Thin.both_axes
  let C := G*(9*A) + (B+2*A+1)
  have hc : B+2*A+1 ≤ C := Nat.le_add_left _ _
  have hc' : A ≤ C := by omega
  have hC : 1 ≤ C := by omega
  refine ⟨C,hC,?_⟩
  intro t ht p hp r s d m D Z Y Q v L hD hq hz hy hd hL hv hqv
  have hn : 2 ≤ A*t^labelExp := (ht.trans (Nat.le_self_pow (by have := Tall.label_lower;omega) _)).trans
    (Nat.le_mul_of_pos_left _ hA)
  have hbudget : G*(9*(A*t^labelExp)) ≤ C*t^labelExp := by
    rw [← Nat.mul_assoc 9 A,← Nat.mul_assoc G]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  obtain ⟨D₀,h₀,hρ,hZ,hY⟩ := Thin.visible hn hD hz hy
  obtain ⟨U,w,hw,he⟩ := scalarize L hL
  obtain ⟨l,⟨F⟩⟩ := hb t ht hd U
  obtain ⟨R,hR⟩ := frame_readout F L he
  have hs : Separate D₀ (fun a x => dot U (v a x)) := by
    constructor
    · intro a i j k l hi hj hk hl h
      simpa only [hw,map_add] using congrArg (dot w) (hq.1 a i j k l (h₀ _ hi) (h₀ _ hj) (h₀ _ hk) (h₀ _ hl) h)
    intro x i j k l hi hj hk hl h
    simpa only [hw,map_add] using congrArg (dot w) (hq.2 x i j k l (h₀ _ hi) (h₀ _ hj) (h₀ _ hk) (h₀ _ hl) h)
  have hv' (a x) (h : D (a,x)) : ‖v a x‖ ≤ (2:ℝ)^(A*t^labelExp) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => by
      rw [Real.norm_eq_abs];exact hv a x h i
  let P : BiAffine r s := ⟨0,0,0,0⟩
  have hsep := separate F P Q hs hZ hY (v:=v)
    (fun a x h => hv a x (h₀ _ h)) (fun a x h => hqv a x (h₀ _ h))
    (fun a x _ => by simp [P,BiAffine.eval])
  let f := Tall.ordinary t F v
  obtain ⟨S,hS,hden,hrow,hcol⟩ := hg (9*(A*t^labelExp)) (by omega) D₀ f hρ
    (Tall.ordinary_separate F t hsep)
  have hsub : ∀ u, S u → D u := fun u hu => h₀ u (hS u hu)
  let J := (Tall.exceptional t F)ᶜ
  refine ⟨S,hsub,B,hc,l,U,F,R,hR,?_,?_⟩
  · exact ⟨fun a _ _ _ _ hi hj hk hl => hsep.1 a _ _ _ _ (hS _ hi) (hS _ hj) (hS _ hk) (hS _ hl),
      fun x _ _ _ _ hi hj hk hl => hsep.2 x _ _ _ _ (hS _ hi) (hS _ hj) (hS _ hk) (hS _ hl)⟩
  · refine ⟨(eps_le hbudget).trans hden,hz.mono (Nat.mul_le_mul_right _ hc'),
      hy.mono (Nat.mul_le_mul_right _ hc'),?_,?_,?_,?_,?_,?_,?_⟩
    · have hj : J.card ≤ l := by simpa only [Fintype.card_fin] using Finset.card_le_univ J
      exact hj.trans (F.size.trans (hd.trans (Nat.mul_le_mul_right _ hc')))
    · intro a x h i
      exact (Tall.ordinary_bound F t (hv' a x (hsub _ h)) i).trans
        (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left _ hC))
    · intro a x h i
      exact forms_congr F Q (hqv a x (hsub _ h)) (idx J i)
    · exact fun a => (hrow a).restrict (fun _ h => h) hbudget
    · exact fun x => (hcol x).restrict (fun _ h => h) hbudget
    · have hl (a) (h : ∃ x, S (a,x)) : ∃ x, D₀ (a,x) := ⟨_,hS _ h.choose_spec⟩
      exact fun _ _ _ _ h₁ h₂ h₃ h₄ => hZ _ _ _ _ (hl _ h₁) (hl _ h₂) (hl _ h₃) (hl _ h₄)
    · have hr (x) (h : ∃ a, S (a,x)) : ∃ a, D₀ (a,x) := ⟨_,hS _ h.choose_spec⟩
      exact fun _ _ _ _ h₁ h₂ h₃ h₄ => hY _ _ _ _ (hr _ h₁) (hr _ h₂) (hr _ h₃) (hr _ h₄)

#print axioms vector_frame

end Cyclic.Orders.Joint.Fraction
end
