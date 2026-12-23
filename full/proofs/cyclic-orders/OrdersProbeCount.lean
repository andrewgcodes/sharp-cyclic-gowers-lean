import OrdersProbeGroup

/-! A family of small translates in the projected group gives
a cardinality bound in the original real target. Only differences
in the same translate are lifted to integer words. -/
noncomputable section
namespace Cyclic.Orders.Joint.Probe
open Finset
open Cube (pr)
open Sharp (eps)
open NearFour (Vec)
open NearFour.Metric (Close)
open Cyclic.Orders.Joint.Drift (Space step real)
open Denom.Exact (IBox)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {p r n l : ℕ} {U : Vec r} {W : Submodule ℝ (Vec r)} {D : ℝ}
open NearFour.Slope (Gap)
variable {X : Type} {B R : ℝ}

theorem count_real (hg : Gap U W R) (f : X → ℝ) (T : Finset (Space U W))
    (hT : T.card ≤ 2^n) (hf : ∀ x, ∃ z ∈ T, Close (step U W) D (real U W (f x)-z))
    (hl : D+D+r*R ≤ 2^l) :
    ∃ F : Finset ℝ, F.card ≤ 2^(n+(l+2)*r) ∧ ∀ x, f x ∈ F := by
  choose z hz he using hf
  let c := fun y => if h : ∃ x, z x = y then f (Classical.choose h) else 0
  have hc (x : X) : ∃ x', z x' = z x ∧ c (z x) = f x' := by
    have h : ∃ x', z x' = z x := ⟨x,rfl⟩
    exact ⟨Classical.choose h,Classical.choose_spec h,dif_pos h⟩
  refine ⟨T.image c + Menu.alphabet l U,?_,?_⟩
  · rw [pow_add]
    exact card_add_le.trans (Nat.mul_le_mul (card_image_le.trans hT) (Menu.alphabet_bound U l))
  intro x
  obtain ⟨y,hy,hc⟩ := hc x
  have h := (he x).add (he y).neg
  rw [hy,← sub_eq_add_neg,sub_sub_sub_cancel_right,← map_sub] at h
  have hx := Drift.restore hg h hl
  exact mem_add.mpr ⟨c (z x),mem_image_of_mem _ (hz x),f x-f y,
    Menu.mem_alphabet.mpr hx,by rw [hc,add_sub_cancel]⟩

theorem Net.count [Fact (Nat.Prime p)] {I : Type} {Q : I → ZMod p →+ Space U W} (hQ : Net U W D n Q)
    (hg : Gap U W R) (f : X → ℝ)
    (hf : ∀ x, ∃ y ∈ generated Q, Close (step U W) B (real U W (f x)-y))
    (hl : (B+D)+(B+D)+r*R ≤ 2^l) :
    ∃ F : Finset ℝ, F.card ≤ 2^(n+(l+2)*r) ∧ ∀ x, f x ∈ F := by
  obtain ⟨T,hT,h⟩ := hQ.covers
  refine count_real hg f T hT (fun x => ?_) hl
  obtain ⟨y,hy,h₀⟩ := hf x
  obtain ⟨u,hu,h₁⟩ := h y hy
  exact ⟨u,hu,by simpa only [sub_add_sub_cancel] using h₀.add h₁⟩

#print axioms count_real
#print axioms Net.count
end Cyclic.Orders.Joint.Probe
end
