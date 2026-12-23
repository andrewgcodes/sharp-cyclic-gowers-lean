import SharpBalanceIterate

/-! Each resonance reduces the sum of the weights. Only finitely
many tests are requested at a node of this induction, so the final
family and period threshold are still finite. -/
noncomputable section
namespace Cyclic.Sharp.Balance
open Coord Finset
open scoped Classical
set_option autoImplicit false
variable {δ η ρ : ℝ} {D : ℕ}

def Generic (A : Entry) (δ η ρ : ℝ) (D : ℕ) :=
  ∃ (T : Finset (Test A.model)) (S : Finset Transfer.Source) (R : Finset Entry) (P : ℕ),
    Covered S D ∧ ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p → ∀ g : Cycle A.model p,
      Avoid T g.path → Instance A δ η ρ D S R p g

def Reduction : Prop :=
  ∀ {d : ℕ} {G : Model d} (L : Test G),
    ∃ (e : ℕ) (H : Model e) (q : H.Space → G.Space) (P : ℕ),
      cost H < cost G ∧ Continuous q ∧
      ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p → ∀ g : Cycle G p, L.hit g.path →
        ∃ g' : Cycle H p, ∀ n : ℤ, G.project (g.path n) = q (H.project (g'.path n))

lemma one_branch (hr : Reduction) (A : Entry)
    (ih : ∀ B : Entry, cost B.model < cost A.model → Step B δ η ρ D)
    (L : Test A.model) :
    ∃ (S : Finset Transfer.Source) (R : Finset Entry) (P : ℕ), Covered S D ∧
      ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p → ∀ g : Cycle A.model p,
        L.hit g.path → Instance A δ η ρ D S R p g := by
  obtain ⟨e,H,q,Q,hc,hq,h⟩ := hr L
  obtain ⟨S,R,P,hs,hw⟩ := ih (A.adapt H q hq) hc
  refine ⟨S,R,max P Q,hs,?_⟩
  intro p _ hp ht g hl
  obtain ⟨g',hg⟩ := h p hp ((le_max_right _ _).trans ht) g hl
  unfold Instance
  rw [A.eval_adapt H q hq g g' hg]
  exact hw p hp ((le_max_left _ _).trans ht) g'

theorem step_of_generic (hr : Reduction) (h : ∀ A, Generic A δ η ρ D) :
    ∀ A, Step A δ η ρ D := by
  suffices ∀ n, ∀ A : Entry, cost A.model = n → Step A δ η ρ D from fun A => this _ A rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A hA
    obtain ⟨T,S,R,P,hS,hgood⟩ := h A
    have hi (B : Entry) (hb : cost B.model < cost A.model) : Step B δ η ρ D :=
      ih _ (hb.trans_eq hA) B rfl
    choose S' R' P' h' using one_branch hr A hi
    let U := S ∪ T.biUnion S'
    let V := R ∪ T.biUnion R'
    have hu : Covered U D := by
      intro a ha
      rcases mem_union.mp ha with h₁|h₂
      · exact hS a h₁
      obtain ⟨L,_,ht⟩ := mem_biUnion.mp h₂
      exact (h' L).1 _ ht
    refine ⟨U,V,max P (T.sup P'),hu,?_⟩
    intro p _ hp ht g f hf he
    by_cases hg : Avoid T g.path
    · rcases hgood p hp ((le_max_left _ _).trans ht) g hg f hf he with ⟨_,hw⟩|hw
      · exact Or.inl ⟨hu,hw.mono subset_union_left⟩
      · exact Or.inr (hw.mono subset_union_left)
    unfold Avoid at hg
    push Not at hg
    obtain ⟨L,hl,hbad⟩ := hg
    have hl' : P' L ≤ p := (le_sup (f := P') hl).trans ((le_max_right _ _).trans ht)
    rcases (h' L).2 p hp hl' g hbad f hf he with ⟨_,hw⟩|hw
    · exact Or.inl ⟨hu,hw.mono fun _ hx => mem_union_right _ (mem_biUnion.mpr ⟨L,hl,hx⟩)⟩
    · exact Or.inr (hw.mono fun _ hx => mem_union_right _ (mem_biUnion.mpr ⟨L,hl,hx⟩))

#print axioms step_of_generic
end Cyclic.Sharp.Balance
end
