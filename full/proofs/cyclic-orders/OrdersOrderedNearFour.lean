import OrdersOrderedNearFourReduce
import OrdersOrderedNearFourBSG

/-! Exact polynomial lifts over the prime cycle. The input and joint
defect bounds are uniform over the number and magnitude of the labels.
The torsion statement allows any surjective additive readout of a real
vector space. The common multiplier is chosen before scalar readout. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Sharp (eps)
open Finset
open Cube (len pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n a c r s d : ℕ} {V G : Type}

open GraphLift
open scoped Pointwise

theorem Lifts.mono {Z : ZMod p → Vec d} (hz : Lifts n Z) (h : n ≤ a) : Lifts a Z where
  size := hz.size.trans h
  bound x i := (hz.bound x i).trans (pow_le_pow_right₀ (by norm_num) h)
  character := hz.character
  regular := ordered_regular.mpr ((ordered_regular.mp hz.regular).mono h)

theorem quad_lifts (A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ {p : ℕ} [Fact (Nat.Prime p)] {V : Type} [AddCommGroup V] [Module ℝ V]
        (D : ZMod p → Prop) (q : ZMod p → V), eps (A*n) ≤ pr (Quadruples D q) →
        ∃ S : ZMod p → Prop, (∀ x, S x → D x) ∧ eps (C*n) ≤ pr S ∧
          ∃ (r : ℕ) (Z : ZMod p → Vec r) (U : Vec r →ₗ[ℝ] V) (c : V),
            Lifts (C*n) Z ∧ ∀ x, S x → q x = c + U (Z x) := by
  obtain ⟨b,hb,h⟩ := many_lifts (72*A)
  refine ⟨b,hb,?_⟩
  intro n hn p _ V _ _ D q hq
  obtain ⟨S,hS,hs,hd⟩ := graph_bsg (show 1 ≤ A*n by exact Nat.mul_pos hA (by omega)) hq
  rw [← mul_assoc] at hs hd
  obtain ⟨T,hT,ht,hr⟩ := h n hn S q hs hd
  exact ⟨(· ∈ T),fun _ hx => hS _ (hT hx),len_pr.mpr ht,hr⟩

theorem torsion_lifts : TorsionLifts := by
  intro A hA
  obtain ⟨a,_,ha⟩ := Torsion.reduce (72*A)
  obtain ⟨b,hb,h⟩ := many_lifts a
  refine ⟨a+b,by omega,?_⟩
  intro n hn p _ G V _ _ _ π hπ D q hq
  obtain ⟨S,hS,hs,hd⟩ := graph_bsg (show 1 ≤ A*n by exact Nat.mul_pos hA (by omega)) hq
  rw [← mul_assoc] at hs hd
  obtain ⟨T,u,o,f,hT,ht,hu,hub,hf,hd'⟩ := ha n hn π hπ S q hs hd
  obtain ⟨W,hW,hw,d,Z,U,C,hZ,he⟩ := h n hn T f ht hd'
  have h₁ : a*n ≤ (a+b)*n := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have h₂ : b*n ≤ (a+b)*n := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  obtain ⟨y,hy⟩ := hπ (u • q o)
  refine ⟨(· ∈ W),fun _ hx => hS _ (hT (hW hx)),(eps_le h₂).trans (len_pr.mpr hw),
    d,u,Z,U,y+C,hu,hub.trans (Nat.pow_le_pow_right (by decide) h₁),hZ.mono h₂,?_⟩
  intro x hx
  rw [add_assoc,← he x hx,map_add,hy,hf x (hW hx),smul_sub]
  abel

#check graph_lifts
#print axioms graph_lifts
#check tagged_lifts
#print axioms tagged_lifts
#check quad_lifts
#print axioms quad_lifts
#check torsion_lifts
#print axioms torsion_lifts
end Cyclic.Orders.NearFour
end
