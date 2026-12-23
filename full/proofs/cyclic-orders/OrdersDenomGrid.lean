import OrdersDenomGridUniform
import OrdersCoordExactFourDefs
import OrdersFibreExactFourCenter
import Mathlib.Tactic.FinCases

/-! Simultaneous denominators for arbitrary separately additive forms on
small active lifts. Every slot can have its own starting radius. Only a
factor Q is lost in each, irrespective of the accuracy in the first. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.DenomGrid
open Finset Function
open scoped Classical BigOperators
set_option autoImplicit false
variable {p m r Q : ℕ} [NeZero p] {γ : Fin m → ZMod p} {χ : Fin r → ZMod p}
  {R S T ζ : ℝ}

theorem center_sum {X : Type} (s : Finset X) (y : X → ZMod p) (c : ZMod p)
    (hs : s.card ≤ Q) (hQ : 0 < Q) (hR : 0 ≤ R) (hR' : R < 1/2)
    (hy : ∀ j, |center (c * y j)| ≤ R/Q) :
    |center (c * ∑ j ∈ s, y j)| ≤ R ∧
    center (c * ∑ j ∈ s, y j) = ∑ j ∈ s, center (c * y j) := by
  have hb : |∑ j ∈ s, center (c * y j)| ≤ R := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ s, R/(Q:ℝ) := sum_le_sum fun j _ => hy j
      _ = s.card * (R/(Q:ℝ)) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ (Q:ℝ) * (R/(Q:ℝ)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity)
      _ = R := mul_div_cancel₀ R (by positivity)
  suffices he : center (c * ∑ j ∈ s, y j) = ∑ j ∈ s, center (c * y j) from
    ⟨he.symm ▸ hb,he⟩
  apply center_unique _ (hb.trans_lt hR')
  let π : ℝ →+ UnitAddCircle := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))
  change _ = π (∑ j ∈ s, center (c * y j))
  rw [Finset.mul_sum,map_sum,map_sum]
  exact sum_congr rfl fun j _ => (center_circle (c * y j)).symm

theorem small_sum {X : Type} (s : Finset X) (u : X → Vec m)
    (hs : s.card ≤ Q) (hQ : 0 < Q) (hR : 0 ≤ R) (hR' : R < 1/2)
    (hu : ∀ j, smallActive γ χ (R/Q) (u j)) :
    smallActive γ χ R (∑ j ∈ s, u j) := by
  unfold smallActive at hu
  choose y ha hb he using hu
  refine ⟨∑ j ∈ s, y j,fun i => (center_sum s y (γ i) hs hQ hR hR' (fun j => ha j i)).1,
    fun i => (center_sum s y (χ i) hs hQ hR hR' (fun j => hb j i)).1,?_⟩
  funext i
  rw [Finset.sum_apply]
  exact (sum_congr rfl fun j _ => congrFun (he j) i).trans
    (center_sum s y (γ i) hs hQ hR hR' (fun j => ha j i)).2.symm

theorem active {ι : Type} [Fintype ι] (F : (ι → Vec m) → ℝ) (hF : Separate F)
    (W : ι → ℝ) (hQ : 0 < Q) (hζ : 3 * ζ * (Q:ℝ)^3 < 1)
    (hW : ∀ i, 0 ≤ W i ∧ W i < 1/2)
    (h : ∀ y, (∀ i, smallActive γ χ (W i) (y i)) → Near Q ζ (F y)) :
    ∃ q : ℕ, 0 < q ∧ q ≤ Q ^ (2 ^ Fintype.card ι) ∧
      ∀ y, (∀ i, smallActive γ χ (W i / Q) (y i)) →
        ∃ a : ℤ, |(q:ℝ) * F y - a| ≤ q * ζ := by
  refine uniform F hF (fun i => smallActive γ χ (W i))
    (fun i => smallActive γ χ (W i / Q)) hζ ?_ ?_ h
  · rintro i v ⟨y,ha,hb,he⟩
    have hle := div_le_self (hW i).1 (Nat.one_le_cast.mpr hQ : 1 ≤ (Q:ℝ))
    exact ⟨y,ha.mono hle,hb.mono hle,he⟩
  · intro i X u s hs hu
    exact small_sum s u hs hQ (hW i).1 (hW i).2 hu

theorem bilinear (B : Vec m →ₗ[ℝ] Vec m →ₗ[ℝ] ℝ) (hQ : 0 < Q)
    (hζ : 3 * ζ * (Q:ℝ)^3 < 1)
    (hR : 0 ≤ R) (hR' : R < 1/2) (hS : 0 ≤ S) (hS' : S < 1/2)
    (h : ∀ x y, smallActive γ χ R x → smallActive γ χ S y →
      ∃ q : ℕ, 0 < q ∧ q ≤ Q ∧ ∃ a : ℤ, |B x y - a / (q:ℝ)| ≤ ζ) :
    ∃ q : ℕ, 0 < q ∧ q ≤ Q^4 ∧ ∀ x y,
      smallActive γ χ (R/Q) x → smallActive γ χ (S/Q) y →
      ∃ a : ℤ, |(q:ℝ) * B x y - a| ≤ q * ζ := by
  let F : (Fin 2 → Vec m) → ℝ := fun u => B (u 0) (u 1)
  have hF : Separate F := by
    intro u i a b
    fin_cases i <;> simp [F,update,map_add]
  let W : Fin 2 → ℝ := ![R,S]
  have hW : ∀ i, 0 ≤ W i ∧ W i < 1/2 := by
    rw [Fin.forall_fin_two]
    exact ⟨⟨hR,hR'⟩,⟨hS,hS'⟩⟩
  obtain ⟨q,hq,hb,hh⟩ := active (γ := γ) (χ := χ) F hF W hQ hζ hW
    (fun u hu => h _ _ (hu 0) (hu 1))
  rw [Fintype.card_fin] at hb
  refine ⟨q,hq,hb,?_⟩
  intro x y hx hy
  exact hh ![x,y] (Fin.forall_fin_two.mpr ⟨hx,hy⟩)

theorem trilinear (B : Tri m) (hQ : 0 < Q) (hζ : 3 * ζ * (Q:ℝ)^3 < 1)
    (hR : 0 ≤ R) (hR' : R < 1/2) (hS : 0 ≤ S) (hS' : S < 1/2)
    (hT : 0 ≤ T) (hT' : T < 1/2)
    (h : ∀ x y z, smallActive γ χ R x → smallActive γ χ S y → smallActive γ χ T z →
      ∃ q : ℕ, 0 < q ∧ q ≤ Q ∧ ∃ a : ℤ, |B x y z - a / (q:ℝ)| ≤ ζ) :
    ∃ q : ℕ, 0 < q ∧ q ≤ Q^8 ∧ ∀ x y z,
      smallActive γ χ (R/Q) x → smallActive γ χ (S/Q) y → smallActive γ χ (T/Q) z →
      ∃ a : ℤ, |(q:ℝ) * B x y z - a| ≤ q * ζ := by
  let F : (Fin 3 → Vec m) → ℝ := fun u => B (u 0) (u 1) (u 2)
  have hF : Separate F := by
    intro u i a b
    fin_cases i <;> simp [F,update,map_add]
  let W : Fin 3 → ℝ := ![R,S,T]
  have hW : ∀ i, 0 ≤ W i ∧ W i < 1/2 := by
    rw [Fin.forall_fin_succ,Fin.forall_fin_two]
    exact ⟨⟨hR,hR'⟩,⟨hS,hS'⟩,⟨hT,hT'⟩⟩
  obtain ⟨q,hq,hb,hh⟩ := active (γ := γ) (χ := χ) F hF W hQ hζ hW
    (fun u hu => h _ _ _ (hu 0) (hu 1) (hu 2))
  rw [Fintype.card_fin] at hb
  refine ⟨q,hq,hb,?_⟩
  intro x y z hx hy hz
  apply hh ![x,y,z]
  rw [Fin.forall_fin_succ,Fin.forall_fin_two]
  exact ⟨hx,hy,hz⟩

#print axioms active
#print axioms bilinear
#print axioms trilinear
end Cyclic.Orders.NearFour.Exact.DenomGrid
end
