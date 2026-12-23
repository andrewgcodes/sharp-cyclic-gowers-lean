import OrdersResponseProjected
import OrdersResponsePrice

/-! Fit all replicas jointly, once in each role. Successive
thinning keeps the identities on the true projections. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Freiman Separate)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

open Cube (pr)
variable {p k : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]

def JointCharts (n m : ℕ) (E : Point (ZMod p) → Prop)
    (R S T : Fin k → ZMod p → ZMod p → V) : Prop :=
  (∃ j ≤ n, ∃ l ≤ m, Chart j l (fstDom E) (fun a b i => R i a b)) ∧
  (∃ j ≤ n, ∃ l ≤ m, Chart j l (sndDom E) (fun a b i => S i a b)) ∧
  (∃ j ≤ n, ∃ l ≤ m, Chart j l (trdDom E) (fun a b i => T i a b))

theorem joint_charts (b : ℕ) (hb : 1 ≤ b) (A : ℕ) (ha : 1 ≤ A) (k : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ M : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], M ≤ p →
    ∀ {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → V}
      {v : Fin k → Point (ZMod p)} {R S T : Fin k → ZMod p → ZMod p → V},
      eps (A*t^b) ≤ pr D → (∀ i, Decomposition D F (v i) (R i) (S i) (T i)) →
      ∃ E, (∀ z, E z → D z) ∧ eps (C*t^b) ≤ pr E ∧
        JointCharts (C*t^b) (C*t^(b+1)) E R S T := by
  obtain ⟨U,_,hu⟩ := projected (V:=Fin k → V) b hb A ha
  obtain ⟨J,_,hj⟩ := projected (V:=Fin k → V) b hb (U+A+1) (by omega)
  obtain ⟨L,_,hl⟩ := projected (V:=Fin k → V) b hb (J+(U+A+1)+1) (by omega)
  let C := L+(J+(U+A+1)+1)+1
  refine ⟨C,by unfold C;omega,fun t ht => ?_⟩
  obtain ⟨M₀,h₀⟩ := hu t ht
  obtain ⟨M₁,h₁⟩ := hj t ht
  obtain ⟨M₂,h₂⟩ := hl t ht
  refine ⟨max M₀ (max M₁ M₂),?_⟩
  intro p _ hp D F v R S T hd hf
  obtain ⟨P,hP,hp',H₀⟩ := h₀ (by omega) (first _) hd (stack (fun i => (hf i).first))
  have hs : Separate (sndDom P) (fun a b i => S i a b) := by
    refine shrink (stack (fun i => (hf i).second)) ?_
    rintro z ⟨b,hb⟩
    exact ⟨b,hP _ hb⟩
  obtain ⟨Q,hQ,hq',H₁⟩ := h₁ (by omega) (second _) hp' hs
  have hq (z) (hz : Q z) : D z := hP _ (hQ _ hz)
  have ht' : Separate (trdDom Q) (fun a b i => T i a b) := by
    refine shrink (stack (fun i => (hf i).third)) ?_
    rintro z ⟨b,hb⟩
    exact ⟨b,hq _ hb⟩
  obtain ⟨E,hE,he,H₂⟩ := h₂ (by omega) (third _) hq' ht'
  have hle (j u) (hj : j ≤ C) : j*t^u ≤ C*t^u := Nat.mul_le_mul_right _ hj
  refine ⟨E,fun z hz => hq _ (hE _ hz),he,
    ⟨_,hle U b (by unfold C;omega),_,hle U (b+1) (by unfold C;omega),H₀.restrict ?_⟩,
    ⟨_,hle J b (by unfold C;omega),_,hle J (b+1) (by unfold C;omega),H₁.restrict ?_⟩,
    ⟨_,hle L b (by unfold C;omega),_,hle L (b+1) (by unfold C;omega),H₂⟩⟩
  · rintro z ⟨a,ha⟩
    exact ⟨a,hQ _ (hE _ ha)⟩
  rintro z ⟨a,ha⟩
  exact ⟨a,hE _ ha⟩

#print axioms joint_charts
end Cyclic.Orders.Joint.Response
end
