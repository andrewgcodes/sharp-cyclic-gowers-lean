import OrdersMomentsCommonZero

/-! All fixed orders at depth zero, including the exact applications. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube Nil
open scoped Classical BigOperators
set_option autoImplicit false

open Sharp (eps)
variable {k d L a b : ℕ} {H : Type} [AddCommGroup H] [Fintype H]

theorem common_zero_exact (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {H : Type} [AddCommGroup H] [Fintype H] {L d : ℕ},
      2 ≤ L → d ≤ L → ∀ (u : Fin d → ℝ) (f : H → ℝ),
      (∀ c : Params k H, (Moments.box u).holds (2^L) (alt (fun t => f (slot t c)))) →
      NP (k-1) (L^C) f := by
  obtain ⟨C,hC,h⟩ := common_zero k hk
  refine ⟨C,hC,?_⟩
  intro H _ _ L d hL hd u f hf
  obtain ⟨g,hg,he⟩ := h hL hd u f (η := 0) le_rfl (by simp [hf,Gowers.pr_expect])
  rw [mul_zero] at he
  have heq : f = g := by
    funext x
    by_contra hx
    exact he.not_gt (Law.prob_pos _ _ (Law.unif_positive x) hx)
  exact heq.symm ▸ hg

theorem common_base_unif (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {H : Type} [AddCommGroup H] [Fintype H] {L : ℕ}, 2 ≤ L →
    ∀ {η : ℝ}, 0 ≤ η → ∀ {F : Finset (H → ℝ)}, Dict 0 L F → ∀ g : H → ℝ,
    pr (fun c : Params k H => ¬Good 0 L F g c) ≤ η →
    ∃ f, NP (k-1) (L^C) f ∧ ∃ F', Dict 0 (L^C) F' ∧
      pr (fun x => ¬N 0 (L^C) F' {x} (g x - f x)) ≤ C*η := by
  by_cases he : k = 1
  · subst k
    refine ⟨1,le_rfl,?_⟩
    intro H _ _ L hL η hη F hF g hg
    obtain ⟨a,ha⟩ := common_edge (F := F) (L := L) g
    simp only [pow_one,Nat.cast_one,one_mul]
    exact ⟨_,NP.const H 0 L a,F,hF,ha.trans hg⟩
  obtain ⟨C,hC,h⟩ := common_zero k (by omega)
  refine ⟨C,hC,?_⟩
  intro H _ _ L hL η hη F hF g hg
  have hh := h hL hF.1 (fun j : Fin F.card => (F.equivFin.symm j).1 0) g hη
    ((pr_mono fun c hc hgood => hc (N.constant_box hgood)).trans hg)
  obtain ⟨f,hf,heq⟩ := hh
  refine ⟨f,hf,∅,⟨by simp,by simp⟩,(pr_mono ?_).trans heq⟩
  intro x hx hgf
  apply hx
  rw [hgf,sub_self]
  exact N.zero

theorem common_base {k a b : ℕ} (hk : 1 ≤ k) : Common 0 k a b := by
  obtain ⟨C,hC,h⟩ := common_base_unif k hk
  refine ⟨C,hC,fun L hL => ⟨0,?_⟩⟩
  intro p _ _ η hη _ U hU g hg
  exact h hL ((eps_pos _).le.trans hη) hU g hg

theorem exact_zero (a b : ℕ) : Exact 0 a b := by
  refine ⟨2,by decide,fun L hL => ⟨0,?_⟩⟩
  intro p _ _ F hF g hg
  let f := fun _ : Domain p a b => g 0
  have ht : L + 1 ≤ L^2 := by nlinarith
  refine ⟨insert f F,⟨(card_insert_le _ _).trans (by have := hF.1;omega),?_⟩,?_⟩
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact NP.const _ _ _ _
    · exact (hF.2 z hz).mono (by omega)
  intro x
  let c : Params 1 (Domain p a b) := (fun _ => -x,x)
  have he := hg c
  unfold Good at he
  rw [← Moments.signed_full] at he
  change N 0 L F _ (Moments.diff univ g c) at he
  rw [show (univ : Word 1) = {0} by ext i; simp [Subsingleton.elim i 0],Moments.diff_singleton] at he
  simp only [c,add_neg_cancel] at he
  have hz := (zero_args {x} he).weaken le_rfl le_rfl (subset_insert f F) (Subset.refl _)
  have hu := hz.add (N.term (mem_insert_self f F) Span.nil)
  change N 0 (L+1) _ _ (g x - g 0 + g 0) at hu
  rw [sub_add_cancel] at hu
  exact hu.mono ht

#print axioms common_zero_exact
#print axioms common_base_unif
#print axioms common_base
#print axioms exact_zero
end Cyclic.Orders.Agreement
end
