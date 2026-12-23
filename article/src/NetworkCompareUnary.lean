import NetworkCompareTags
import NetworkCompareLabels

noncomputable section
open Finset
open scoped Classical
namespace Cyclic.Network
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {n d k : ℕ}

open scoped Pointwise
open Cube (len values defects pr)
namespace Compare
variable {A : Finset V} {K : ℝ} {S : H → Prop} {E : H × H × H → Prop}
variable {B : H → H → V} {F : Finset (H → V)}

variable {W : Fin k → V} {T : H → Vec d}
variable [Module ℚ V] {P : H → Map d V}
variable {p q r s : H → V}

variable {u : H × H} {p' q' r' : H → V}

omit [AddCommGroup H] in
lemma unary_mono (hn : 2 ≤ n) (hk : 2 ≤ K) {D : Map d V}
    (h : TagsMap (n^9) (K^6) W T D) :
    TagsMap (n^81) (K^16) W T D :=
  Tagged.mono h (Nat.pow_le_pow_right (by omega) (by decide))
    (pow_le_pow_right₀ (by linarith : 1 ≤ K) (by decide))

omit [AddCommGroup H] in
lemma unary_add (hn : 2 ≤ n) {D D' : Map d V}
    (h : TagsMap (n^27) (K^10) W T D) (h' : TagsMap (n^9) (K^6) W T D') :
    TagsMap (n^81) (K^16) W T (D + D') := by
  have hs := Tagged.add h (Tagged.mono h' (Nat.pow_le_pow_right (by omega)
    (show 9 ≤ 27 by decide)) le_rfl) (hn.trans (Nat.le_self_pow (by decide) n))
  rw [← pow_mul,← pow_add] at hs
  exact hs

/-- Combine the constant anchor difference with the first unary term. The
other two terms vanish at the anchor. -/
theorem separate (hn : 2 ≤ n) (hk : 2 ≤ K) (h : Observed n K B S T P W)
    (hE : 1/K^18 ≤ pr E)
    (hf : ∀ t, E t → Frame K B S p q r s t)
    (hf' : ∀ t, E t → Frame K B S p q r s (shift u t))
    (hs : ∀ t, E t → Shifts K B u p' q' r' t) :
    ∃ D₁ D₂ D₃ : H → Map d V, ∀ t, E t →
      sumMap P t - sumMap P (shift u t) = D₁ t.1 + D₂ t.2.1 + D₃ t.2.2 ∧
      TagsMap (n^81) (K^16) W T (D₁ t.1) ∧
      TagsMap (n^81) (K^16) W T (D₂ t.2.1) ∧
      TagsMap (n^81) (K^16) W T (D₃ t.2.2) := by
  have hK : 0 < K := by linarith
  obtain ⟨t₀,h₀⟩ := Cube.pr_exists (lt_of_lt_of_le (by positivity) hE)
  let D := sumMap P t₀ - sumMap P (shift u t₀)
  let D₁ := fun a => D + unary P u.1 t₀.1 a
  let D₂ := unary P u.2 t₀.2.1
  let D₃ := unary P (-(u.1+u.2)) t₀.2.2
  have hc : TagsMap (n^27) (K^10) W T D := triple_difference hn h
    (hf t₀ h₀) (hf' t₀ h₀) (shift_total _ _).symm
  refine ⟨D₁,D₂,D₃,?_⟩
  intro t ht
  obtain ⟨h₁,h₂,h₃⟩ := (hf t ht).1
  obtain ⟨h₁',h₂',h₃'⟩ := (hf' t ht).1
  obtain ⟨g₁,g₂,g₃⟩ := (hf t₀ h₀).1
  obtain ⟨g₁',g₂',g₃'⟩ := (hf' t₀ h₀).1
  obtain ⟨j₁,j₂,j₃⟩ := hs t ht
  obtain ⟨i₁,i₂,i₃⟩ := hs t₀ h₀
  refine ⟨?_,unary_add hn hc (unary_difference hn h h₁ h₁' g₁ g₁' j₁ i₁),
    unary_mono hn hk (unary_difference hn h h₂ h₂' g₂ g₂' j₂ i₂),
    unary_mono hn hk (unary_difference hn h h₃ h₃' g₃ g₃' j₃ i₃)⟩
  dsimp only [D₁,D₂,D₃,D,sumMap,shift,unary]
  abel

#print axioms separate

end Compare
end Cyclic.Network
end
