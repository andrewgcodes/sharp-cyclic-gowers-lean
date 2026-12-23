import OrdersUnitsNearFourHomDefs
import OrdersLayersNearFourDefs
import OrdersApexNearFourLaw

/-! A single distance comes from a lifted translation. A parallel
realization uses one shared matrix group for each sampled family. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Gowers.Glue
set_option autoImplicit false

def ShearHom.atOne {r s : ℕ} (B : ShearHom r s) (x : Vec r) :
    Vec ((shear r s).dim 1) := (shear r s).coords 1 (fun _ => B.B x)

def D (b t C : ℕ) {p k : ℕ} (ρ : DistFn p k) : Prop :=
  ∃ r s : ℕ, r ≤ C*t^(b+1) ∧ s ≤ C*t^(b+1) ∧
    ∃ (B : ShearHom r s) (u : X p k → Vec r), AffineLift u ∧
      ∀ x y, ρ x y = ((shear r s).model 1).dist (B.atOne (u x)) (B.atOne (u y))

lemma D.mono {b t C C' p k : ℕ} {ρ : DistFn p k} (h : D b t C ρ) (hle : C ≤ C') :
    D b t C' ρ := by
  obtain ⟨r,s,hr,hs,h⟩ := h
  exact ⟨r,s,hr.trans (Nat.mul_le_mul_right _ hle),hs.trans (Nat.mul_le_mul_right _ hle),h⟩

lemma D.monotone (b : ℕ) : MonotoneGeometry (D b) := fun h hle => D.mono h hle

def Parallel (p k R : ℕ) (L : ℝ) (g : X p k → ℝ) : Prop :=
  ∃ (r s m : Fin (2*k) → ℕ) (_hm : ∀ i, NeZero (m i)),
    (∀ i, r i ≤ R ∧ s i ≤ R ∧ m i ≤ R) ∧
    ∃ u : ∀ i, X p k → Vec ((shear (r i) (s i)).dim (m i)),
      (∀ i, ((shear (r i) (s i)).model (m i)).Polynomial (u i)) ∧
      ∀ x y δ, 0 ≤ δ →
        (∀ i, ((shear (r i) (s i)).model (m i)).dist (u i x) (u i y) ≤ δ) →
          |g x - g y| ≤ L*δ

def RealizeArrays (b : ℕ) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ {t p k : ℕ} [NeZero p],
    2 ≤ t → k ≤ 3 → ∀ {g : X p k → ℝ},
    arrays (D b t A) (2^(A*t^(2*b+1))) ((2:ℝ)^(A*t^b)) g →
    Parallel p k (C*t^(b+1)) ((2:ℝ)^(C*t^b)) g

#print axioms D.monotone
end Cyclic.Orders.NearFour
end
