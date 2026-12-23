import OrdersPartnersFlagEnergy
import OrdersFlagDefs

noncomputable section
namespace Cyclic.Orders.Flag
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open Gowers
open Sharp (Z Grid eps)
open NearFour (Regular)

variable {p m M B n : ℕ} [NeZero p] [NeZero M]
    {u : ZMod p → Z m} {w : ZMod p → ℝ} {Q : Finset (ZMod p)}

/-- The labels and their multiplicities may depend on the base point.
Only one lower bound on the mean mass at the intended label is needed. -/
theorem digit_fourth_array (hu : Regular n u) (hw : ∀ t, 0 ≤ w t) (hm : (𝔼 t, w t) = 1)
    (hq : ∀ ξ, (𝔼 t, (w t:ℂ)*chi ξ t) ≠ 0 → ξ ∈ Q)
    (D : Finset (Z m)) (hD : D.card ≤ 2^n)
    (hd : eps n ≤ 𝔼 t, if u t ∈ D then w t else 0)
    {ι : Type} [Fintype ι] (v : ZMod p → ι → Z m) (hv : ∀ x i j, (v x i j).natAbs ≤ B)
    (hM : 4*B < M) (a : ZMod p → ι → ℝ) (ha : ∀ x i, 0 ≤ a x i)
    (hs : eps n ≤ 𝔼 x, ∑ i with v x i = u x, a x i) (ℓ : Z m →+ ℝ) :
    eps (9*n) ≤ 𝔼 θ : Grid M m, ∑ ξ ∈ Q,
      ‖hat (fun x => ∑ i, (a x i : ℂ) * (Sharp.phase (v x i) θ * e (ℓ (v x i)))) ξ‖^4 :=
  Digits.threshold hd hs (Digits.energy hu hw hm hq hD hv hM ha ℓ)

/-- The fixed alphabet version used for coherent vertex masks. -/
theorem digit_fourth : DigitFourth := by
  intro p m M B n _ _ u w Q hu hw hm hq D hD hd ι _ v hv hM a ha hs ℓ
  exact digit_fourth_array hu hw hm hq D hD hd (fun _ => v) (fun _ => hv) hM a ha hs ℓ

theorem digit_fourth_single (hu : Regular n u) (hw : ∀ t, 0 ≤ w t) (hm : (𝔼 t, w t) = 1)
    (hq : ∀ ξ, (𝔼 t, (w t:ℂ)*chi ξ t) ≠ 0 → ξ ∈ Q)
    (D : Finset (Z m)) (hD : D.card ≤ 2^n)
    (hd : eps n ≤ 𝔼 t, if u t ∈ D then w t else 0)
    (hv : ∀ x j, (u x j).natAbs ≤ B) (hM : 4*B < M)
    (a : ZMod p → ℝ) (ha : ∀ x, 0 ≤ a x) (hs : eps n ≤ 𝔼 x, a x) (ℓ : Z m →+ ℝ) :
    eps (9*n) ≤ 𝔼 θ : Grid M m, ∑ ξ ∈ Q,
      ‖hat (fun x => (a x:ℂ) * (Sharp.phase (u x) θ * e (ℓ (u x)))) ξ‖^4 := by
  simpa using digit_fourth_array hu hw hm hq D hD hd
    (fun x (_ : Unit) => u x) (fun x _ => hv x) hM (fun x _ => a x)
    (fun x _ => ha x) (by simpa using hs) ℓ

#print axioms digit_fourth_array
#print axioms digit_fourth
#print axioms digit_fourth_single

end Cyclic.Orders.Flag
end
