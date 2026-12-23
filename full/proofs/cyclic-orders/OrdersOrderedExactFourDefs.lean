import OrdersPromoteExactFourDefs
import OrdersBracketNearFourDefs
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

variable {p n t r d A C : ℕ}

def slopePeriod (χ : Fin r → ZMod p) : AddSubgroup (Vec r) where
  carrier := {v | ∃ z : Fin r → ℤ, (∀ i, v i = (z i:ℝ)) ∧ (∑ i, (z i:ZMod p)*χ i) = 0}
  zero_mem' := ⟨0,by simp,by simp⟩
  add_mem' := by
    rintro v w ⟨a,ha,h⟩ ⟨b,hb,k⟩
    exact ⟨a+b,by simp [ha,hb],by simp [add_mul,sum_add_distrib,h,k]⟩
  neg_mem' := by
    rintro _ ⟨a,ha,h⟩
    exact ⟨-a,by simp [ha],by simp [sum_neg_distrib,h]⟩

abbrev Slope (χ : Fin r → ZMod p) := Vec r ⧸ slopePeriod χ
def slopeMk (χ : Fin r → ZMod p) : Vec r →+ Slope χ := QuotientAddGroup.mk' (slopePeriod χ)

def slopeCell (χ : Fin r → ZMod p) (R : ℝ) : Set (Slope χ) :=
  {s | ∃ v, slopeMk χ v = s ∧ ∀ i, |v i| ≤ R}

def SlopeExpansion : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ R : ℕ,
    ∀ {p r : ℕ} [Fact (Nat.Prime p)], R ≤ p →
    ∀ (Y : ZMod p → Vec r) (χ : Fin r → ZMod p) (B : Set (Slope χ)),
      Lifts (A*t^8) Y → (∀ i x, ∃ m : ℤ, Y x i = ((χ i*x).val:ℝ)/p + m) →
      SymmZero B →
      HalvingCover (sums (2^(t^9)) B) (sums (2^(A*t^9)) (slopeCell χ 2)) (A*t^17) →
      ∃ (d : ℕ) (Y₁ : ZMod p → Vec (r+d)), Lifts (C*t^8) Y₁ ∧
        (∀ x i, Y₁ x (i.castAdd d) = Y x i) ∧
        ∀ v, slopeMk χ v ∈ B → ∃ w : Vec (r+d), ‖w‖ ≤ (2:ℝ)^(C*t^9) ∧
          ∀ x β, Realizes Y₁ x β → ∃ m : ℤ,
            (∑ i : Fin r, v i * β (i.castAdd d)) - (∑ i, w i * β i) = m

theorem slopeCell_symm (χ : Fin r → ZMod p) : SymmZero (slopeCell χ 2) := by
  refine ⟨⟨0,map_zero _,by simp⟩,?_⟩
  rintro _ ⟨v,rfl,h⟩
  exact ⟨-v,map_neg _ _,fun i => by simpa only [Pi.neg_apply,abs_neg] using h i⟩

#print SlopeExpansion
end Cyclic.Orders.NearFour.Exact
end
