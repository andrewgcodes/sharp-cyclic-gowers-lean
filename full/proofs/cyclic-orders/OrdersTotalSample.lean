import OrdersTotalExtend

/-! The extension can be used for any adaptive choice
of labels on the new table while keeping the same inverse power
for transfer back to the prime. -/
noncomputable section
namespace Cyclic.Orders.Joint.Total
open Finset Sharp
open Cube (pr pr_mono pr_range pr_congr pr_pair pr_pair_rev)
open Denom.Exact (ev IBox)
open NearFour.Exact.Spectral (boxBalls)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n m d b k l : ℕ} [NeZero p]
variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]



open Response (Point)

def Transport {p : ℕ} [Fact (Nat.Prime p)] (C n l : ℕ) (A : Point (ZMod p) → Prop) (q : Point (ZMod p) → ℝ)
    (b : ℕ) (P : Fin d → ℝ) :=
  ∃ (G : Corners.Triple (2*2^l) → ℝ) (E : Corners.Triple (2*2^l) → Prop),
    Coefficients.chain (boxBalls b P) 3 (C*(n+4)) G ∧
    (∀ x, G x ∈ Coefficients.alphabet (Cube.values q) 3) ∧
    eps (C*(n+4)) ≤ pr E ∧ Window.Lines E G (IBox b P) ∧
    ∀ (U : ℝ → Prop) (t : ℕ), eps t ≤ pr (fun x => E x ∧ U (G x)) →
      eps (t+(n+3)) ≤ pr (fun x => A x ∧ U (q x))

lemma alphabet_mono {L T : Finset V} (h : L ⊆ T) (n : ℕ) :
    Coefficients.alphabet L n ⊆ Coefficients.alphabet T n := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Coefficients.alphabet,Coefficients.alphabet]
    exact image_mono _ (product_subset_product ih (product_subset_product ih ih))

theorem apply_local :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {p n l d b : ℕ} [Fact (Nat.Prime p)],
    ∀ {A : Point (ZMod p) → Prop} {q : Point (ZMod p) → ℝ} {P : Fin d → ℝ},
      Window.Local n l A q (IBox b P) → Transport C n l A q b P := by
  obtain ⟨C,hC,h⟩ := extend (V:=ℝ)
  refine ⟨C,hC,?_⟩
  intro p n l d b _ A q P hA
  obtain ⟨S,g,hμ,hL,hg,hT⟩ := hA
  obtain ⟨G,E,hG,hv,hE,he,hq⟩ := h (n:=n+4) (by omega) S g P hμ hL
  have hs : Cube.values g ⊆ Cube.values q := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    obtain ⟨x,hx⟩ := hg i
    rw [hx]
    exact Cube.value_mem q x
  refine ⟨G,E,hG,fun x => alphabet_mono hs _ (hv x),he,hq,?_⟩
  intro U t ht
  apply hT U t
  apply ht.trans
  apply pr_mono
  intro x hx
  exact ⟨(hE x hx.1).1,(hE x hx.1).2 ▸ hx.2⟩

#print axioms apply_local
end Cyclic.Orders.Joint.Total
end
