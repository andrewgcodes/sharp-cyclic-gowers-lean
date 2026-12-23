import OrdersTestCost

/-! Normalize the scalar phase test. No bound on the input
coordinates or the size of the padding set enters the conclusion. -/
noncomputable section
namespace Cyclic.Orders.Joint.Test
open Finset
open Sharp (Grid Z phase)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {m n M J : ℕ} {I X W : Type} [Fintype X] [Fintype W]
open Sharp (eps)
open Menu (eval cost)
variable [Fintype I] [Nonempty W] {k s : ℕ}

def Sparse (A : I → Z m) (z : W → I) (q J : ℕ) :=
  Function.Injective (A ∘ z) ∧
  ∀ U : Finset (I → ℤ), (∀ u ∈ U, cost u ≤ 2^q) →
    (U.image (eval A)).card ≤ 2^J * Fintype.card W

omit [Nonempty W] in
theorem Sparse.visited {A : I → Z m} {z : W → I} {q : ℕ}
    (h : Sparse A z q J) (hn : n+1 ≤ 2^q) :
    (visits n (A ∘ z) A).card ≤ 2^J*Fintype.card W := by
  let U := univ.image (word (n:=n) z)
  have hu : ∀ u ∈ U, cost u ≤ 2^q := by
    intro u hu
    obtain ⟨x,_,rfl⟩ := mem_image.mp hu
    exact (word_cost _ _).trans hn
  apply le_trans _ (h.2 U hu)
  apply card_le_card
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  exact mem_image.mpr ⟨word z x,mem_image_of_mem _ hx,word_read z A x⟩

set_option maxHeartbeats 1200000 in
theorem approximate {A : I → Z m} (o : I) (ho : A o = 0) {z : W → I}
    (h : Sparse A z (horizon k s) J) (hk : J+2 ≤ 2^k) (f : I → ℝ) (hf : f o = 0)
    (ht : Flat (2^horizon k s) A f) :
    ∃ L : Z m →+ ℝ, ∀ i, |f i - L (A i) - round (f i - L (A i))| ≤ eps s := by
  let g := NearFour.Torsion.phase ∘ f
  have hg (i) : ‖g i‖ = 1 := by
    rw [show g i = _ from Signal.phase_eq (f i)]
    exact Denom.Scalar.norm_phase _
  have hl := length_cost (s:=s) hk
  have he := aligned (n:=depth k s*(J+2)) z A f
    (fun w hw => ht w (hw.trans hl))
  have hz : g o = 1 := by simp [g,hf]
  obtain ⟨χ,hχ⟩ := extend (d:=depth k s) (δ:=tol k s) (eps_pos _).le (Nat.one_le_pow _ _ (by decide)) (weight_cost hk)
    A g hg o ho hz z h.1 he (h.visited (by omega))
  refine ⟨-χ.turnForm,fun i => ?_⟩
  have hh := ((χ.rounded (A i) (f i)).trans (hχ i)).trans (tolerance_cost hk)
  linarith only [hh,eps_pos s]

#print axioms approximate
end Cyclic.Orders.Joint.Test
end
