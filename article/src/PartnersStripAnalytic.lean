import PartnersStripSum
import PartnersStripCommon

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Partners.Strip
open Counting Cube
set_option autoImplicit false

variable {p j d m : ℕ} {f g : H p j → ℝ} {X Y ell : Fin d → H p j → ℚ}
  {α : Fin d → ℝ} {U : H p j → H p j → ℝ} {C : H p j → Finset ℝ}


variable [NeZero p]

def stepSet (U : H p j → H p j → ℝ) (C : H p j → Finset ℝ) (Y : Fin d → H p j → ℚ)
    (α : Fin d → ℝ) (m : ℕ) (a : J p j) :=
  let D := defects (U (ρ p j a))
  let V := C (ρ p j a)
  (D-D) - ((V-V)-(V-V)) - carries Y α a m

def stepBits (m : ℕ) := m+m + ((m+m)+(m+m)) + carryBits m

lemma step_size (hd : d ≤ m) (hu : ∀ a, LowDefect m (U a)) (hc : ∀ a, Few m (C a))
    (Y : Fin d → H p j → ℚ) (α : Fin d → ℝ) (a : J p j) :
    Few (stepBits m) (stepSet U C Y α m a) := by
  have h₀ : Few m (defects (U (ρ p j a))) := hu _
  have h₁ := (hc (ρ p j a)).minus (hc (ρ p j a))
  exact ((h₀.minus h₀).minus (h₁.minus h₁)).minus (carries_size hd Y α a)

def residual (g : H p j → ℝ) (U : H p j → H p j → ℝ) (X Y ell : Fin d → H p j → ℚ)
    (α : Fin d → ℝ) (a x : H p j) :=
  Cube.deriv g a x - U a x - productRows X Y ell α a x

def reduced (g : H p j → ℝ) (X Y : Fin d → H p j → ℚ) (α : Fin d → ℝ) :=
  (g ∘ ρ p j) - Zsum X Y α

omit [NeZero p] in
lemma plane_residual (g : H p j → ℝ) (U : H p j → H p j → ℝ)
    (X Y ell : Fin d → H p j → ℚ) (α : Fin d → ℝ) (x a b c : J p j) :
    plane (fun v => residual g U X Y ell α (ρ p j a) (ρ p j v)) x b c =
      plane (Cube.deriv (g ∘ ρ p j) a) x b c -
      plane (fun v => U (ρ p j a) (ρ p j v)) x b c -
      plane (fun v => productRows X Y ell α (ρ p j a) (ρ p j v)) x b c := by
  simp only [plane,residual,Cube.deriv,Function.comp_apply,map_add]
  abel

lemma plane_defects (f : H p j → ℝ) (x b c : J p j) :
    -plane (fun v => f (ρ p j v)) x b c ∈ defects f - defects f := by
  refine mem_sub.mpr ⟨_,defect_mem f (ρ p j (x+c)) (ρ p j b),_,
    defect_mem f (ρ p j x) (ρ p j b),?_⟩
  simp only [plane,defect,map_add,show ρ p j x + ρ p j c + ρ p j b =
    ρ p j x + ρ p j b + ρ p j c by abel]
  abel


lemma step_mem (hX : ∀ i, Char m (X i)) (hY : ∀ i, Char m (Y i))
    (hi : ∀ i a, Whole (ell i a + X i a)) (hb : ∀ i a, |ell i a| ≤ (2:ℚ)^m)
    (x a b c : J p j) (h : four (fun z =>
      residual g U X Y ell α (ρ p j z.2) (ρ p j z.1) ∈ C (ρ p j z.2)) (x,a,b,c)) :
    delta (reduced g X Y α) (x,a,b,c) ∈ stepSet U C Y α m a := by
  obtain ⟨e,he,heq⟩ := sum_carry hX hY hi hb α x a b c
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h
  have hr : plane (fun v => residual g U X Y ell α (ρ p j a) (ρ p j v)) x b c ∈
      (C (ρ p j a)-C (ρ p j a))-(C (ρ p j a)-C (ρ p j a)) :=
    sub_mem_sub (sub_mem_sub h₀ h₁) (sub_mem_sub h₂ h₃)
  rw [plane_residual] at hr
  have hmem := sub_mem_sub (sub_mem_sub (plane_defects (U (ρ p j a)) x b c) hr) he
  rw [reduced,delta_sub,heq,delta_deriv]
  unfold stepSet
  dsimp only
  convert hmem using 1
  abel

theorem step_alphabet (hX : ∀ i, Char m (X i)) (hY : ∀ i, Char m (Y i))
    (hi : ∀ i a, Whole (ell i a + X i a)) (hb : ∀ i a, |ell i a| ≤ (2:ℚ)^m)
    (hg : goodPairs g U (productRows X Y ell α) C) :
    pr (fun z => delta (reduced g X Y α) z ∉ stepSet U C Y α m z.2.1) ≤ 4*ε := by
  apply le_trans _ (four_fail (ρ p j) (ρ_surjective p j)
    (fun z => residual g U X Y ell α z.2 z.1 ∈ C z.2) hg)
  apply pr_mono
  rintro ⟨x,a,b,c⟩ h ht
  exact h (step_mem hX hY hi hb x a b c ht)

/-- Apply the fixed alphabet completion theorem on the auxiliary group. -/
theorem analytic (h : Products m g) :
    ∃ d ≤ m, ∃ (X Y : Fin d → H p j → ℚ) (α : Fin d → ℝ) (q : J p j → ℝ),
      (∀ i, Char m (X i)) ∧ (∀ i, Char m (Y i)) ∧
      pr (fun z => reduced g X Y α z ≠ q z) ≤ 1/100 ∧
      Few (completedBits (stepBits m)) (values (delta q)) := by
  obtain ⟨d,hd,X,Y,ell,α,U,C,hX,hY,hi,hb,hU,hC,hg⟩ := h
  obtain ⟨q,hq,hs⟩ := complete (step_size hd hU hC Y α) (step_alphabet hX hY hi hb hg)
  exact ⟨d,hd,X,Y,α,q,hX,hY,hq,hs⟩

#print axioms step_alphabet
#print axioms analytic

end Cyclic.Partners.Strip
end
