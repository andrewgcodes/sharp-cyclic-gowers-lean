import OrdersCellsFreeze

/-! A fitted chart and a single multiplier on a popular
restriction of any current subdomain. The pair tests are
those on the original rows, even if some endpoints have
since been removed. -/
noncomputable section
namespace Cyclic.Orders.Joint.Catalogue
open Finset
open Cube (pr)
open Response (Pairs)
open Rectify (Admissible)
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p B J : ℕ} {V : Type} [AddCommGroup V]
variable {I X G E C : Type} [Fintype I] [Nonempty I] [Fintype C] [Nonempty C]
    [AddCommGroup X] [AddCommGroup G] [NormedAddCommGroup E]
    {π : E →+ G} {R δ τ : ℝ} {a : ℕ}
    {D : I → Prop} {P : I → ZMod p → Prop} {Z : ZMod p → V}
    {F : I → ZMod p → G} {W : X →+ V} {S : X → Prop}
open Rectify (Within inner base Long)
variable {J' K : Type} [Fintype J'] [NormedSpace ℝ E] {L : ℝ}

lemma order_pos (B : ℕ) : 1 ≤ order B := by
  unfold order Gradient.total Gradient.height Gradient.wide Gradient.three
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

theorem restrict [NeZero p] (hdiv : ∀ g : G, ∀ m : ℕ, 1 ≤ m → ∃ f, m • f = g)
    (T N : J' → ℕ) (d : ZMod p → J' → ℤ) (t : (J' → ℤ) → ZMod p)
    (w : (J' → ℤ) →+ V) (tag : ZMod p → K)
    (hg : Grid B D P Z (Within T) w t) (J : ℕ) [NeZero J]
    (hd : ∀ i, D i → 2*rate B ≤ pr (P i))
    (h : Lawful π B a R τ D P Z F)
    (ha : ∀ i, 2*N i ≤ a*inner (narrow T) i)
    (hb : ∀ i, a ≤ inner (narrow T) i)
    (hπ : Long π L) (hr : Gradient.Enough L ((B+1)^5) R)
    (occ : ZMod p → Prop) (hv : ∀ x, occ x → Within N (d x))
    (he : ∀ x y, occ x → occ y → tag x = tag y → Z x-Z y = w (d x-d y))
    {E₀ : ZMod p × I → Prop} {α : ℝ}
    (hs : ∀ x i, E₀ (x,i) → occ x ∧ D i ∧ P i x)
    (hτ : 0 ≤ τ) (hα : 0 ≤ α) (hp : α ≤ pr E₀) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ order B ∧ ∃ A : I → (J' → ℤ) →+ G, ∃ b : I → K → G,
    ∃ S : ZMod p × I → Prop, (∀ z, S z → E₀ z) ∧
      α^2-waste (Index B J) (1/(1+J*rate B)) τ ≤ (order B:ℝ)*pr S ∧
      ∀ x i, S (x,i) → Close π (radius J' B a R)
        (m • F i x - (A i (d x) + b i (tag x))) := by
  obtain ⟨A,hA⟩ := slopes hdiv T N d t w hg J hd h ha hb hπ hr
  have hx (x y) (ht : tag x = tag y) :
      pr (fun i => (E₀ (x,i) ∧ E₀ (y,i)) ∧ ¬ Admissible π (order B) (radius J' B a R)
        (F i x-F i y-A i (d x-d y))) ≤ waste (Index B J) (1/(1+J*rate B)) τ := by
    by_cases hz : ∃ i, E₀ (x,i) ∧ E₀ (y,i)
    · obtain ⟨i,hi,hj⟩ := hz
      have h₁ := (hs _ _ hi).1
      have h₂ := (hs _ _ hj).1
      apply le_trans _ (hA x y (hv _ h₁) (hv _ h₂) (he x y h₁ h₂ ht))
      exact Cube.pr_mono fun i h' =>
        ⟨⟨(hs _ _ h'.1.1).2.1,(hs _ _ h'.1.1).2.2,(hs _ _ h'.1.2).2.2⟩,h'.2⟩
    have hn : 0 ≤ waste (Index B J) (1/(1+J*rate B)) τ := by
      unfold waste loss₃ loss₅ Counting.size rate
      positivity
    apply le_trans _ hn
    rw [pr,Law.probability]
    apply (Law.unif I).avg_of_le
    intro i _
    split
    · rename_i hi
      exact (hz ⟨i,hi.1⟩).elim
    exact le_rfl
  obtain ⟨m,hm,hm',b,S,hS,hw,hf⟩ := Cells.choose_line (P:=fun x i => E₀ (x,i))
    (order_pos B) tag F d A hx hα hp
  exact ⟨m,hm,hm',fun i => m • A i,b,S,hS,hw,hf⟩

#print axioms restrict
end Cyclic.Orders.Joint.Catalogue
end
