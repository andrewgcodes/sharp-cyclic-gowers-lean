import OrdersNearFourDefs
import SharpCoordChar
import OrdersFibreNearFourDefs

noncomputable section
namespace Cyclic.Orders.Flag
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open Gowers
open Sharp (Z Grid eps)
open NearFour (Regular)

variable {m M : ℕ} [NeZero M]

lemma phase_orth {z : Z m} (hz : ∀ i, (z i).natAbs < M) :
    (𝔼 θ : Grid M m, Sharp.phase z θ) = if z = 0 then (1:ℂ) else 0 := by
  have he : Sharp.red M z = 0 ↔ z = 0 := by
    refine ⟨fun h => ?_,by intro h; rw [h,Sharp.red_zero]⟩
    funext i
    have h0 : (z i : ZMod M) = 0 := congrFun h i
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    have hle := hz i
    by_contra hi
    have hne : z i ≠ 0 := hi
    have ht := Int.natAbs_le_of_dvd_ne_zero hd hne
    omega
  simp only [Sharp.phase_expect,he]

def DigitFourth : Prop :=
  ∀ {p m M B n : ℕ} [NeZero p] [NeZero M] {u : ZMod p → Z m} {w : ZMod p → ℝ}
    {Q : Finset (ZMod p)}, Regular n u → (∀ t, 0 ≤ w t) → (𝔼 t, w t) = 1 →
    (∀ ξ, (𝔼 t, (w t : ℂ) * chi ξ t) ≠ 0 → ξ ∈ Q) →
    ∀ D : Finset (Z m), D.card ≤ 2^n → eps n ≤ (𝔼 t, if u t ∈ D then w t else 0) →
    ∀ {ι : Type} [Fintype ι] (v : ι → Z m), (∀ i j, (v i j).natAbs ≤ B) → 4*B < M →
    ∀ a : ZMod p → ι → ℝ, (∀ x i, 0 ≤ a x i) →
      eps n ≤ (𝔼 x, ∑ i with v i = u x, a x i) →
    ∀ ℓ : Z m →+ ℝ, eps (9*n) ≤ 𝔼 θ : Grid M m,
      ∑ ξ ∈ Q, ‖hat (fun x => ∑ i, (a x i:ℂ) * (Sharp.phase (v i) θ * e (ℓ (v i)))) ξ‖^4

#print DigitFourth
#print axioms phase_orth

end Cyclic.Orders.Flag
end
