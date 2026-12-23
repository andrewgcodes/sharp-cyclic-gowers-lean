import OrdersBracketProduct

/-! Span of homogeneous Lie monomials and exact images on all layers. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open Module Finset
open scoped Classical
set_option autoImplicit false
variable {d e s t B C : ℕ} {G : Model d} {H : Model e}
  {W V : Submodule ℚ (VecQ d)} {b : VecQ d →ₗ[ℚ] ℚ}

namespace Blocks
open Tensor
variable {k : ℕ}

open Dynkin

def homogeneousSpan (H : Model e) (a : Fin d → VecQ e) : Submodule ℚ (VecQ e) :=
  Submodule.span ℚ (Set.range (Word.lie H a))

def weight (G : Model d) : Word (Fin d) → ℕ
  | .atom i => G.w i
  | .pair u v => weight G u + weight G v

variable {a : Fin d → VecQ e} {q : VecQ e →ₗ[ℚ] VecQ d}

theorem word_pure (hd : Dilates H) (ha : ∀ i, Pure H (G.w i) (a i)) (w : Word (Fin d)) :
    Pure H (weight G w) (w.lie H a) := by
  induction w with
  | atom i => exact ha i
  | pair _ _ h₁ h₂ => exact hd.pure h₁ h₂

theorem word_layer (G : Model d) (w : Word (Fin d)) :
    w.lie G letter ∈ G.layerQ (weight G w) := by
  induction w with
  | atom i => exact letter_layer G i
  | pair _ _ h₁ h₂ => exact G.bracketQ_layer h₁ h₂

theorem span_bracket (hq : ∀ w : Word (Fin d), q (w.lie H a) = w.lie G letter)
    (x : VecQ e) (hx : x ∈ homogeneousSpan H a) (y : VecQ e) (hy : y ∈ homogeneousSpan H a) :
    H.bracketQ x y ∈ homogeneousSpan H a ∧ q (H.bracketQ x y) = G.bracketQ (q x) (q y) := by
  induction hx,hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    refine ⟨Submodule.subset_span ⟨.pair u v,rfl⟩,?_⟩
    rw [hq u,hq v]
    exact hq (.pair u v)
  | zero_left | zero_right => simp
  | add_left _ _ _ _ _ _ h₁ h₂ | add_right _ _ _ _ _ _ h₁ h₂ =>
    simp only [map_add,LinearMap.add_apply,h₁.2,h₂.2]
    exact ⟨Submodule.add_mem _ h₁.1 h₂.1,trivial⟩
  | smul_left m _ _ _ _ h | smul_right m _ _ _ _ h =>
    simp only [map_smul,LinearMap.smul_apply,h.2]
    exact ⟨Submodule.smul_mem _ m h.1,trivial⟩

theorem span_dilate (hd : Dilates H) (ha : ∀ i, Pure H (G.w i) (a i))
    (m : ℚ) (x : VecQ e) (hx : x ∈ homogeneousSpan H a) :
    dilate H m x ∈ homogeneousSpan H a := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,rfl⟩ := hx
    rw [(word_pure hd ha w).dilated]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w,rfl⟩)
  | zero => simp
  | add _ _ _ _ h₁ h₂ =>
    rw [map_add]
    exact Submodule.add_mem _ h₁ h₂
  | smul _ _ _ h =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ h

def highPart (H : Model e) (n : ℕ) : VecQ e →ₗ[ℚ] VecQ e where
  toFun x := fun i => if n ≤ H.w i then x i else 0
  map_add' := by intro x y; funext i; by_cases h : n ≤ H.w i <;> simp [h]
  map_smul' := by intro t x; funext i; by_cases h : n ≤ H.w i <;> simp [h]

theorem highPart_mem (n : ℕ) (x : VecQ e) (h : x ∈ H.layerQ n) : highPart H n x = x := by
  funext i
  change (if n ≤ H.w i then x i else 0) = x i
  split
  · rfl
  · next hi => exact (h i (lt_of_not_ge hi)).symm

theorem span_filtered (hd : Dilates H) (ha : ∀ i, Pure H (G.w i) (a i))
    (hq : ∀ w : Word (Fin d), q (w.lie H a) = w.lie G letter)
    (n : ℕ) (x : VecQ e) (hx : x ∈ homogeneousSpan H a) :
    q (highPart H n x) ∈ G.layerQ n := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,rfl⟩ := hx
    have hw := word_pure hd ha w
    by_cases h : n ≤ weight G w
    · rw [highPart_mem n _ (H.layerQ_antitone h hw.layer),hq]
      exact G.layerQ_antitone h (word_layer _ _)
    have hz : highPart H n (w.lie H a) = 0 := by
      funext i
      change (if n ≤ H.w i then w.lie H a i else 0) = 0
      split
      · next hi =>
        by_contra hh
        exact h ((hw i hh) ▸ hi)
      · rfl
    rw [hz,map_zero]
    exact Submodule.zero_mem _
  | zero => simp
  | add _ _ _ _ h₁ h₂ =>
    rw [map_add,map_add]
    exact Submodule.add_mem _ h₁ h₂
  | smul _ _ _ h =>
    rw [map_smul,map_smul]
    exact Submodule.smul_mem _ _ h

theorem span_onto (ha : ∀ i, Pure H (G.w i) (a i))
    (hq : ∀ w : Word (Fin d), q (w.lie H a) = w.lie G letter) (n : ℕ) :
    G.layerQ n ≤ (homogeneousSpan H a ⊓ H.layerQ n).map q := by
  intro y hy
  have he : (∑ i, y i • letter i) = y := by
    funext j
    simp [letter,Finset.sum_apply,Pi.single_apply]
  rw [← he]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  by_cases hi : G.w i < n
  · rw [hy _ hi,zero_smul]
    exact Submodule.zero_mem _
  apply Submodule.smul_mem
  exact ⟨a i,⟨Submodule.subset_span ⟨.atom i,rfl⟩,
    H.layerQ_antitone (le_of_not_gt hi) (ha i).layer⟩,hq (.atom i)⟩

theorem presentation_of_words (hd : Dilates H) (ha : ∀ i, Pure H (G.w i) (a i))
    (hq : ∀ w : Word (Fin d), q (w.lie H a) = w.lie G letter) :
    ∃ P : Units.Presentation H G, ∀ n, (P.S ⊓ H.layerQ n).map P.q = G.layerQ n := by
  let P : Units.Presentation H G := {
    S := homogeneousSpan H a
    q := q
    bracket := span_bracket hq
    lift := fun i => ⟨a i,Submodule.subset_span ⟨.atom i,rfl⟩,(ha i).layer,hq (.atom i)⟩
    grade := span_dilate hd ha
    scale := hd }
  refine ⟨P,fun n => le_antisymm ?_ (span_onto ha hq n)⟩
  rintro _ ⟨x,⟨hx,hn⟩,rfl⟩
  have hs := span_filtered hd ha hq n x hx
  rwa [highPart_mem n x hn] at hs

theorem presentation_of_products {A : Type} [Ring A] [_root_.Algebra ℚ A]
    (hd : Dilates H) (ha : ∀ i, Pure H (G.w i) (a i))
    (T : VecQ e →ₗ[ℚ] A) (hT : ∀ x y, T (H.bracketQ x y) = T x * T y - T y * T x)
    (Q : A →ₗ[ℚ] VecQ d)
    (hQ : ∀ xs : List (Fin d), xs ≠ [] →
      Q (xs.map (fun i => T (a i))).prod = (xs.length : ℚ)⁻¹ • G.rightWord (xs.map letter)) :
    ∃ P : Units.Presentation H G, ∀ n, (P.S ⊓ H.layerQ n).map P.q = G.layerQ n := by
  apply presentation_of_words (q := Q.comp T) hd ha
  intro w
  have he : T (w.lie H a) = w.assoc (fun i => T (a i)) := by
    induction w with
    | atom => rfl
    | pair _ _ hu hv => rw [Word.lie,hT,hu,hv,Word.assoc]
  rw [LinearMap.comp_apply,he]
  exact Dynkin.recover G letter _ Q hQ w

#print axioms span_bracket
#print axioms span_filtered
#print axioms span_onto
#print axioms presentation_of_words
#print axioms presentation_of_products
end Blocks
end Cyclic.Orders.Nil.Model
end
