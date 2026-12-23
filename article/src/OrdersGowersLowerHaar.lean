import OrdersGowersLowerDefs
import OrdersNetworkHaarGroup
import OrdersGowersBalance

/-! On a joint source model there are two possible outcomes.
A horizontal obstruction rules out a synchronized cycle. A lift of a
central translation forces cancellation of the Haar correlation. -/
noncomputable section
namespace Cyclic.Orders.Nil.Lower.Joining
open Balance Sharp.Vertical MeasureTheory Finset
open Sharp (Z)
open scoped ComplexConjugate Classical BigOperators
set_option autoImplicit false
variable {a d e m r p : ℕ} {G : Model d} {H : Model a} {J : Model e}
variable {u : ∀ p : ℕ, [NeZero p] → Cycle (model m r) p}
variable {F : (model m r).Readout} {B : J.Readout} {ε : ℝ}


variable {π : G.Hom (model m r)} {ψ : G.Hom J}

lemma impossible (hu : Free u) {l : Z (dim m r)} (hl : Horizontal (model m r) l)
    (he : ∀ x, pairing l (π.toFun x) = 0) :
    ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
      ∀ g : Cycle G p, ¬ Represents π g (u p) := by
  obtain ⟨P,hP⟩ := hu _ hl
  exact ⟨P,fun p _ hp hm _ hs => hP p hp hm (horizontal_int hl (hs 1) (he _))⟩

lemma e_half : Gowers.e (1/2) = -1 := by
  rw [Gowers.e,← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring

lemma mixed_flip (hf : Pure m r F) (hπ : Continuous π.toFun) (hψ : Continuous ψ.toFun)
    {v : Vec d} (hv : π.toFun v = center m r (1/2)) (hv' : ψ.toFun v = 0) (x : G.Space) :
    mixed F B hπ hψ (G.leftAction v x) = -mixed F B hπ hψ x := by
  obtain ⟨a,rfl⟩ := G.project_surjective x
  rw [G.leftAction_project,mixed_project,π.mul,ψ.mul,hv,hv',J.zero_mul,
    ← Model.leftAction_project,hf,e_half,neg_one_mul,neg_mul,mixed_project]

lemma mixed_zero (hf : Pure m r F) (hπ : Continuous π.toFun) (hψ : Continuous ψ.toFun)
    (hv : ∀ c, ∃ v, π.toFun v = center m r c ∧ ψ.toFun v = 0) :
    (∫ x, mixed F B hπ hψ x ∂G.haar) = 0 := by
  obtain ⟨v,hv,hv'⟩ := hv (1/2)
  have hm := G.haar_invariant v
  have he := integral_map (μ := G.haar) hm.measurable.aemeasurable
    (mixed F B hπ hψ).continuous.aestronglyMeasurable
  rw [hm.map_eq] at he
  simp only [mixed_flip hf hπ hψ hv hv',integral_neg] at he
  linear_combination he / 2

lemma generic (hu : Free u) (hf : Pure m r F) (hε : 0 < ε) (hπ : Continuous π.toFun)
    (hψ : Continuous ψ.toFun)
    (hd : (∃ l, Horizontal (model m r) l ∧ ∀ x, pairing l (π.toFun x) = 0) ∨
      ∀ c, ∃ v, π.toFun v = center m r c ∧ ψ.toFun v = 0) :
    ∃ (T : Finset (Test G)) (P : ℕ), ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
      ∀ g : Cycle G p, Avoid T g.path → bound u F B ε π ψ g := by
  rcases hd with ⟨l,hl,he⟩|hv
  · obtain ⟨P,hP⟩ := impossible hu hl he
    exact ⟨∅,P,fun p _ hp hm g _ hs => (hP p hp hm g hs).elim⟩
  obtain ⟨T,P,hP⟩ := distributed _ G (mixed F B hπ hψ) ε hε
  refine ⟨T,P,?_⟩
  intro p _ hp hm g hg
  have h := hP p hp hm g hg
  rw [mixed_zero hf hπ hψ hv,sub_zero] at h
  exact mixed_bound h

#print axioms impossible
#print axioms mixed_zero
#print axioms generic

end Cyclic.Orders.Nil.Lower.Joining
end
