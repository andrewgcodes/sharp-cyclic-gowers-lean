import OrdersProbeCount

/-! Simultaneous restoration in the three roles. The final lift
to integral words is done only after adding the three errors. -/
noncomputable section
namespace Cyclic.Orders.Joint.Probe
open Finset
open Cube (pr)
open Sharp (eps)
open NearFour (Vec)
open NearFour.Metric (Close)
open Cyclic.Orders.Joint.Drift (Space step real)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {p r n l : ℕ} [Fact (Nat.Prime p)] {U : Vec r} {W : Submodule ℝ (Vec r)} {D : ℝ}
open NearFour.Slope (Gap)
variable {X : Type} {B R : ℝ}

theorem three (I : Fin 3 → Type) (P : ∀ i, I i → ZMod p →+ Space U W)
    (h : ∀ i, Net U W D n (P i)) (hg : Gap U W R)
    (f : X → ℝ)
    (hf : ∀ x, ∃ y : Fin 3 → Space U W, (∀ i, y i ∈ generated (P i)) ∧
      Close (step U W) B (real U W (f x) - (y 0 + y 1 + y 2)))
    (hl : (B+(D+D+D))+(B+(D+D+D))+r*R ≤ 2^l) :
    ∃ F : Finset ℝ, F.card ≤ 2^(n+n+n+(l+2)*r) ∧ ∀ x, f x ∈ F := by
  choose T ht hT using fun i => (h i).covers
  refine count_real hg f (T 0 + T 1 + T 2) ?_ ?_ hl
  · rw [pow_add,pow_add]
    exact card_add_le.trans (Nat.mul_le_mul
      (card_add_le.trans (Nat.mul_le_mul (ht 0) (ht 1))) (ht 2))
  intro x
  obtain ⟨y,hy,h₀⟩ := hf x
  choose z hz he using fun i => hT i _ (hy i)
  refine ⟨_,add_mem_add (add_mem_add (hz 0) (hz 1)) (hz 2),?_⟩
  have hh := h₀.add (((he 0).add (he 1)).add (he 2))
  convert hh using 1
  abel

#print axioms three
end Cyclic.Orders.Joint.Probe
end
