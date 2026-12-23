import OrdersFractionHereditary

/-! Recenter the chosen real positions on a
single popular restriction. Every vector readout uses
these same positions and the same integer words. -/
noncomputable section
namespace Cyclic.Orders.Joint.Fraction
open Finset Module
open NearFour (Vec Lifts Freiman Separate BiAffine)
open NearFour.Exact
open NearFour.Exact.Periods (dot Frame)
open NearFour.Exact.KernelGrid (cast cast_integral cast_surj)
open Sharp (eps)
open Coord (integral)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d r s p l n m B A t : ℕ} {U : Vec d}
open NearFour.Exact.Pivot (axis row eval_expansion combine eval_combine)
variable {D : ZMod p × ZMod p → Prop}
    {Z : ZMod p → Vec r} {Y : ZMod p → Vec s} {f : ZMod p → ZMod p → Vec d}
open Tall (labelExp wordExp entropyExp)
variable [Tall.Scale] {E : ZMod p × ZMod p → Prop} {g : ZMod p → ZMod p → Vec m}
variable {r' s' K : ℕ} {Z' : ZMod p → Vec r'} {Y' : ZMod p → Vec s'}


def price (B : ℕ) := 79*B + 1 + menuCost B

lemma price_mass (ht : 2 ≤ t) {q : ℕ} (hq : q ≤ 5*B*t^labelExp) :
    9*(B*t^labelExp)+1+14*q ≤ price B*t^labelExp := by
  have h : 1 ≤ t^labelExp := Nat.one_le_pow _ _ (by omega)
  unfold price
  rw [add_mul,add_mul,one_mul,mul_assoc 79]
  rw [mul_assoc 5] at hq
  omega

set_option maxHeartbeats 2100000 in
theorem assemble [NeZero p] (ht : 2 ≤ t) (hK : K ≤ B)
    (hd : d ≤ B*t^wordExp) (hm : eps (9*(B*t^labelExp)+1) ≤ pr D)
    (hX : Lifts (B*t^labelExp) Z') (hV : Lifts (B*t^labelExp) Y')
    (hz : Extends Z Z') (hy : Extends Y Y')
    (h₁ : Freiman (fun x => ∃ y, D (x,y)) Z') (h₂ : Freiman (fun y => ∃ x, D (x,y)) Y')
    (F : Frame n (K*t^entropyExp) U l) (L : Vec l →ₗ[ℝ] Vec m)
    (hL : ∀ x y, L (F.axis (f x y)) = g x y)
    (hs : Separate D (fun x y => F.axis (f x y)))
    (hb : ∀ x y, D (x,y) → ‖f x y‖ ≤ (2:ℝ)^n)
    (Q : Fin d → BiAffine r s)
    (hf : ∀ x y, D (x,y) → ∀ i, ∃ z : ℤ, f x y i - (Q i).eval (Z x) (Y y) = z)
    (R : Raw B t D Z' Y' (Tall.ordinary t F f)) (hR : Separate D R.z)
    (S : Finset (Fin R.l → ℤ)) (hS : S.card ≤ 2^(menuCost B*t^entropyExp))
    (hmS : ∀ x y, D (x,y) → R.z x y ∈ S) :
    ∃ E, (∀ z, E z → D z) ∧ eps (price B*t^labelExp) ≤ pr E ∧
      Nonempty (Certificate (price B) t E Z Y g) := by
  let H := Tall.exceptional t F
  let a := pick H R.a
  let v := fun x y => F.axis (f x y)
  have hq : H.card+R.m ≤ 5*B*t^labelExp := by
    have he : H.card ≤ B*t^labelExp := (Tall.exceptions ht F).trans (Nat.mul_le_mul_right _ hK)
    have hr := R.left
    rw [mul_assoc 4] at hr
    rw [mul_assoc 5]
    omega
  have hk : R.l ≤ B*t^wordExp := by
    have hu : Hᶜ.card ≤ l := by simpa only [Fintype.card_fin] using Finset.card_le_univ Hᶜ
    exact R.width.trans (hu.trans (F.size.trans hd))
  obtain ⟨E,hE,he,c,hc,hw,hθ⟩ := narrow_margin hm (onList_separate a hs)
  obtain ⟨W,hW,hfW⟩ := floor_width F a (pick_injective H R.injective) hb
  obtain ⟨P,hP⟩ := angle_congr F a c hz hy hf
  have h₀ : B ≤ price B := by unfold price;omega
  have h₅ : 5*B ≤ price B := by unfold price;omega
  have h₃ := Nat.mul_le_mul_right (t^labelExp) h₀
  have h₄ := Nat.mul_le_mul_right (t^wordExp) h₀
  refine ⟨E,hE,(eps_le (price_mass ht hq)).trans he,
    ⟨⟨r',s',H.card+R.m,R.l,Z',Y',angles (onList a v) c,floors (onList a v),R.z,P,W,S,
      hX.mono h₃,hV.mono h₃,hz,hy,?_,?_,hq.trans (Nat.mul_le_mul_right _ h₅),
      hk.trans h₄,hW.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (hK.trans h₀))),
      hS.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))),
      hc,fun x y h => hP x y (hE _ h),fun x y h => hfW x y (hE _ h),
      fun x y h i => (R.side x y (hE _ h) i).trans (Nat.pow_le_pow_right (by decide) h₄),
      fun x y h => hmS x y (hE _ h),hθ,hw,restrict_pair hR hE,?_⟩⟩⟩
  · have hu (x) (hx : ∃ y, E (x,y)) : ∃ y, D (x,y) := ⟨_,hE _ hx.choose_spec⟩
    exact fun _ _ _ _ u v w z => h₁ _ _ _ _ (hu _ u) (hu _ v) (hu _ w) (hu _ z)
  · have hu (y) (hy : ∃ x, E (x,y)) : ∃ x, D (x,y) := ⟨_,hE _ hy.choose_spec⟩
    exact fun _ _ _ _ u v w z => h₂ _ _ _ _ (hu _ u) (hu _ v) (hu _ w) (hu _ z)
  intro M
  obtain ⟨J,b,u,hJ⟩ := rejoin_angles H v R c (M.comp L)
  refine ⟨J,b,u,fun x y h => ?_⟩
  rw [← hL x y]
  exact hJ x y (hE _ h)

#print axioms price_mass
#print axioms assemble

end Cyclic.Orders.Joint.Fraction
end
