import OrdersTotalLines

/-! Extract a total chain. On the retained set its values
are literally the original sampled entries, and every internal line
still has the same signed error bound. -/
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



theorem extend :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {p n d b : ℕ} [NeZero p], 2 ≤ n →
    ∀ (A : Corners.Triple p → Prop) (q : Corners.Triple p → V) (P : Fin d → V),
      eps n ≤ pr A → Window.Lines A q (IBox b P) →
      ∃ (G : Corners.Triple p → V) (E : Corners.Triple p → Prop),
        Coefficients.chain (boxBalls b P) 3 (C*n) G ∧
        (∀ x, G x ∈ Coefficients.alphabet (Cube.values q) 3) ∧
        (∀ x, E x → A x ∧ G x = q x) ∧ eps (C*n) ≤ pr E ∧
        Window.Lines E G (IBox b P) := by
  obtain ⟨C,hC,h⟩ := Coefficients.fit 3
  refine ⟨C,hC,?_⟩
  intro p n d b _ hn A q P hp hq
  obtain ⟨G,hG,he,hv⟩ := h hn (boxBalls b P) A q (Cube.values q) hp
    (hereditary A q P hq) (fun x _ => Cube.value_mem q x)
  refine ⟨G,fun x => A x ∧ G x = q x,hG,hv,fun _ hx => hx,he,?_⟩
  intro i x y u v hx hy hu hv h₀ h₁
  rw [hx.2,hy.2,hu.2,hv.2]
  exact hq i x y u v hx.1 hy.1 hu.1 hv.1 h₀ h₁

#print axioms extend
end Cyclic.Orders.Joint.Total
end
