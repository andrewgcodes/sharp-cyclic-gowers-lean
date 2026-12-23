import OrdersAgreementCover
import OrdersControlDescend
import OrdersNetworkReverseDefs

/-! A single translated section retains the full point-agreement density.
The change in complexity depends only on the degree and ambient rank,
independently of the height of the prime-power cover. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Sharp (eps)
set_option autoImplicit false

theorem descend_popular (k b : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {p a c n L : ℕ} [NeZero p], ∀ h : a ≤ c, 2 ≤ L →
      ∀ (A : Domain p a b → Prop) (q : Domain p a b → ℝ) {f : Domain p c b → ℝ},
      NP (k-1) L f →
      eps n ≤ Cube.pr (fun x => A (project p b h x) ∧ q (project p b h x) = f x) →
      ∃ (B : Domain p a b → Prop) (g : Domain p a b → ℝ),
        (∀ x, B x → A x) ∧ eps n ≤ Cube.pr B ∧
        NP (k-1) (L^C) g ∧ ∀ x, B x → q x = g x := by
  obtain ⟨C,hC,hd⟩ := NP.descend (k-1) b
  refine ⟨C,hC,?_⟩
  intro p a c n L _ h hL A q f hf he
  obtain ⟨v,hv,hm⟩ := fix_section h (fun x => A (project p b h x) ∧ q (project p b h x) = f x)
  have ht := he.trans hm
  simp only [project_section h hv] at ht
  exact ⟨_,fun x => f (sectionAt v x),fun _ hx => hx.1,ht,hd (N := p^a) hL v hf,
    fun _ hx => hx.2⟩

variable {k j a b c : ℕ}

/-- The label on the cover only needs to match the pullback on S. -/
theorem reverse_section_label (h : a ≤ c) (hr : Reverse k j c b) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∃ P : ℕ, ∀ {n p : ℕ} [Fact (Nat.Prime p)],
    P ≤ p → 2 ≤ n → n ≤ L →
    ∀ (A : Domain p a b → Prop) (q : Domain p a b → ℝ)
      (S : Domain p c b → Prop) (u : Domain p c b → ℝ),
    (∀ x, S x → A (project p b h x)) → (∀ x, S x → q (project p b h x) = u x) →
    eps n ≤ Cube.pr (exactCube (d := k) S u) → Layered k j L S u →
    ∃ (B : Domain p a b → Prop) (g : Domain p a b → ℝ),
      (∀ x, B x → A x) ∧ eps (C*n) ≤ Cube.pr B ∧
      NP (k-1) (L^C) g ∧ ∀ x, B x → q x = g x := by
  obtain ⟨R,hR,hr'⟩ := hr
  obtain ⟨D,hD,hd⟩ := descend_popular k b
  refine ⟨R*D,Nat.mul_pos hR hD,fun L hL => ?_⟩
  obtain ⟨P,hP⟩ := hr' L hL
  refine ⟨P,?_⟩
  intro n p _ hp hn hnL A q S u hS hu he hl
  obtain ⟨f,hf,hpop⟩ := hP hp hn hnL S u he hl
  have hmass : eps (R*n) ≤ Cube.pr (fun x => A (project p b h x) ∧
      q (project p b h x) = f x) :=
    hpop.trans (Cube.pr_mono fun x hx => ⟨hS x hx.1,(hu x hx.1).trans hx.2⟩)
  have hsize : 2 ≤ L^R := hL.trans (Nat.le_self_pow (by omega) _)
  obtain ⟨B,g,hB,hb,hg,hq⟩ := hd h hsize A q hf hmass
  rw [← pow_mul] at hg
  have hle : R*n ≤ R*D*n := Nat.mul_le_mul_right n (Nat.le_mul_of_pos_right R hD)
  exact ⟨B,g,hB,(eps_le hle).trans hb,hg,hq⟩

theorem reverse_section (h : a ≤ c) (hr : Reverse k j c b) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∃ P : ℕ, ∀ {n p : ℕ} [Fact (Nat.Prime p)],
    P ≤ p → 2 ≤ n → n ≤ L →
    ∀ (A : Domain p a b → Prop) (q : Domain p a b → ℝ) (S : Domain p c b → Prop),
    (∀ x, S x → A (project p b h x)) →
    eps n ≤ Cube.pr (exactCube (d := k) S (q ∘ project p b h)) →
    Layered k j L S (q ∘ project p b h) →
    ∃ (B : Domain p a b → Prop) (g : Domain p a b → ℝ),
      (∀ x, B x → A x) ∧ eps (C*n) ≤ Cube.pr B ∧
      NP (k-1) (L^C) g ∧ ∀ x, B x → q x = g x := by
  obtain ⟨C,hC,hR⟩ := reverse_section_label h hr
  refine ⟨C,hC,fun L hL => ?_⟩
  obtain ⟨P,hP⟩ := hR L hL
  refine ⟨P,?_⟩
  intro n p _ hp hn hnL A q S hS
  exact hP hp hn hnL A q S (q ∘ project p b h) hS (fun _ _ => rfl)

#check @descend_popular
#check @reverse_section
#print axioms descend_popular
#print axioms reverse_section_label
#print axioms reverse_section
end Cyclic.Orders.Agreement
end
