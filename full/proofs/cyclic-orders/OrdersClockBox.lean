import OrdersClockFrame

/-! The field-linear extension yields one generator per
coordinate, with the original signed integer digits as
coefficients. No height bound is required on the extension. -/
noncomputable section
namespace Cyclic.Orders.Joint.Drift
open Finset
open NearFour (Vec)
open NearFour.Slope (Y read Gap Rep)
open NearFour.Metric (Close)
open Denom.Exact (IBox)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {r n : ℕ} {U : Vec r} {W : Submodule ℝ (Vec r)} {R D : ℝ}
variable {p : ℕ} [Fact (Nat.Prime p)] {G X I : Type} [AddCommGroup G] [Fintype I]

lemma annihilated (f : ZMod p →+ G) : p • f = 0 := by
  ext t
  change p • f t = 0
  rw [← map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul,map_zero]

lemma precompose [Module (ZMod p) (ZMod p →+ G)]
    (f : ZMod p →+ G) (a t : ZMod p) : (a • f) t = f (a*t) := by
  rw [← ZMod.natCast_zmod_val a,Nat.cast_smul_eq_nsmul,← nsmul_eq_mul,map_nsmul]
  rfl

theorem boxed [Module (ZMod p) G] (v : X → I → ℤ) (P : X → G)
    (hb : ∀ x i, (v x i).natAbs ≤ 2^n)
    (hh : ∀ {J : Type} [Fintype J], Fintype.card J ≤ Fintype.card I+1 →
      ∀ (f : J → X) (a : J → ZMod p),
      (∑ j, a j • (fun i => (v (f j) i : ZMod p))) = 0 → ∑ j, a j • P (f j) = 0) :
    ∃ Z : Fin (Fintype.card I) → G, ∀ x, IBox n Z (P x) := by
  let V := fun x i => (v x i : ZMod p)
  obtain ⟨L,hL⟩ := frame V P hh
  let Z := fun i : I => L (Pi.single i 1)
  refine ⟨Z ∘ (Fintype.equivFin I).symm,fun x => ?_⟩
  have ht : V x = ∑ i, (v x i:ZMod p) • (Pi.single i 1 : I → ZMod p) := by
    funext i
    simp [V,Finset.sum_apply,Pi.single_apply]
  have H := hL x
  rw [ht,map_sum] at H
  simp only [Int.cast_smul_eq_zsmul,map_zsmul] at H
  rw [← H]
  exact Menu.layout Z (v x) (hb x)

theorem private_box (v : X → I → ℤ) (P : X → ZMod p →+ Space U W)
    (hb : ∀ x i, (v x i).natAbs ≤ 2^n)
    (h : ∀ {J : Type} [Fintype J], Fintype.card J ≤ Fintype.card I+1 →
      ∀ (f : J → X) (a : J → ZMod p), (∀ i, ∑ j, a j*(v (f j) i:ZMod p) = 0) →
        linear (P ∘ f) a = 0) :
    ∃ Z : Fin (Fintype.card I) → (ZMod p →+ Space U W), ∀ x, IBox n Z (P x) := by
  let _ : Module (ZMod p) (ZMod p →+ Space U W) :=
    AddCommGroup.zmodModule (annihilated (p:=p))
  let V := fun x i => (v x i : ZMod p)
  have hh {J : Type} [Fintype J] (hc : Fintype.card J ≤ Fintype.card I+1)
      (f : J → X) (a : J → ZMod p) (he : ∑ j, a j • V (f j) = 0) :
      ∑ j, a j • P (f j) = 0 := by
    have H := h hc f a (fun i => by
      simpa only [V,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun he i)
    apply AddMonoidHom.ext
    intro t
    have H' := DFunLike.congr_fun H t
    simp only [AddMonoidHom.finsetSum_apply,precompose]
    exact H'
  exact boxed (p:=p) v P hb hh

#print axioms private_box
end Cyclic.Orders.Joint.Drift
end
