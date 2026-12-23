import OrdersGowersFlagTrack
import OrdersGowersFlagAmplify
import OrdersDenomFlag
import OrdersReturnNearFourStack

/-! Symmetrize a fourth-mass graph before extracting any new individual
frequency. The proper terms left by the carries are removed by a second
application of the same kernel argument. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers
open NearFour (Vec Lifts Regular)
open NearFour.Exact (Tracks edge)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {r m d p n A j : ℕ}

namespace Freeze
open Weights

lemma size (r : ℕ) {t : ℕ} (ht : 2 ≤ t) (ha : 1 ≤ A)
    (hm : m ≤ A*t^2) (hd : d ≤ A*t^(r+1)) (hr : 2 ≤ r) :
    m+d ≤ 2^((r+5)*(A*t^2)) := by
  have h₀ : A ≤ A*t^2 := Nat.le_mul_of_pos_right _ (by positivity)
  have h₁ : t ≤ A*t^2 :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) t).trans (Nat.le_mul_of_pos_left _ ha)
  have h₂ := Nat.mul_le_mul_left (r+1) h₁
  have h₃ : 1+A+t*(r+1) ≤ (r+5)*(A*t^2) := by
    rw [Nat.mul_comm t (r+1),Nat.add_mul r 5]
    rw [Nat.add_mul r 1 (A*t^2), one_mul] at h₂
    omega
  calc
    m+d ≤ A*t^(r+1)+A*t^(r+1) := Nat.add_le_add (hm.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))) hd
    _ = 2*A*t^(r+1) := by ring
    _ ≤ 2^1 * 2^A * (2^t)^(r+1) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by decide) Nat.lt_two_pow_self.le)
        (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ ≤ _ := by
      rw [← pow_mul,← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) h₃

variable [Fact (Nat.Prime p)] {f : ZMod p → ℂ}
  {γ : Fin m → ZMod p} {χ : Fin d → ZMod p} {Z : ZMod p → Vec m}

theorem symmetric_mass (hr : 2 ≤ r) (hp : r < p) (hJ : PhaseJensen p r m)
    {C : ℕ} (hC : 1 ≤ C) (amp : Amplifies r C) (hj : 2 ≤ j)
    (hsize : m+d ≤ 2^j) (hf : Bdd f) (hz : Lifts j Z)
    (T : Tensor r m) (b : Fin r → X p r → Vec m →ₗ[ℝ] ℝ) (hb : Proper b)
    (h : Strong j (der f) γ χ (input T Z b)) :
    ∃ (T' : Tensor r m) (s : X p r), (∀ z (σ : Equiv.Perm (Fin r)), T' (z ∘ σ) = T' z) ∧
      Strong (C*(phaseCost r*(C*j))) (der f) γ χ (shifted T' Z s) := by
  obtain ⟨s,_,diag⟩ := amp hj hsize hf hb h
  obtain ⟨a,y,hh⟩ := diag hJ
  have h₁ : j ≤ C*j := Nat.le_mul_of_pos_left _ hC
  have h₂ : C*j ≤ phaseCost r*(C*j) := Nat.le_mul_of_pos_left _ (phaseCost_pos _)
  have hz' : Regular (C*j) Z := (NearFour.PairProof.lift_up hz h₁).regular
  obtain ⟨S,hS,hpop,T',hsymm,b',hb',hval⟩ := freeze_phase hr hp hz' T s a y hh
  have hl : Strong (phaseCost r*(C*j)) (der f) γ χ (input T' Z b') :=
    Strong.restrict (V := phase (shifted T Z s) a y (commonSlope r)) h₂ hpop
      (fun x hx => ⟨hS x hx,hval x hx⟩)
  have hd' := hsize.trans (Nat.pow_le_pow_right (by decide) (h₁.trans h₂))
  obtain ⟨s',hs',_⟩ := amp (hj.trans (h₁.trans h₂)) hd' hf hb' hl
  exact ⟨T',s',hsymm,hs'⟩

theorem extract (hn : 1 ≤ n) (hf : Bdd f) (hz : Lifts n Z) (hc : ∀ x, NearFour.Exact.Congruent γ x (Z x))
    (hclock : ∃ i, γ i = 1) (T : Tensor r m) (s : X p r)
    (hsymm : ∀ z (σ : Equiv.Perm (Fin r)), T (z ∘ σ) = T z)
    (h : Strong n (der f) γ χ (shifted T Z s)) :
    ∃ E ξ, Packet n f γ χ Z T s E ξ := by
  let E := good n (der f) γ χ (shifted T Z s)
  have hξ (x : X p r) : ∃ ξ, E x →
      Tracks γ χ (2^n) (shifted T Z s x) ξ ∧ eps n ≤ ‖hat (der f x) ξ‖ := by
    by_cases hx : E x
    · obtain ⟨ξ,hξ,hm⟩ := Weights.choose (der_bound hf x) (P := Tracks γ χ (2^n) (shifted T Z s x))
        hn hx
      exact ⟨ξ,fun _ => ⟨hξ,hm⟩⟩
    exact ⟨0,fun h' => (hx h').elim⟩
  choose ξ he using hξ
  exact ⟨E,ξ,hz,hc,hclock,hsymm,h,fun x hx => (he x hx).2,fun x hx => (he x hx).1⟩

#print axioms symmetric_mass
#print axioms extract
end Freeze
end Cyclic.Orders.Flag
end
