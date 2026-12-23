import SharpGowersClockSync
import SharpNetworkClock
import SharpControlReduce

/-! The one-step clock condition is preserved on every resonance
branch. The only dimension bound needed for Haar cancellation concerns
the competitor before suspension. -/
noncomputable section
namespace Cyclic.Sharp.Obstruction.Joining
open Coord Balance Vertical MeasureTheory Finset
open Control.Period (H)
open scoped ComplexConjugate Classical BigOperators
set_option autoImplicit false
variable {a d e r p : ℕ} {G : Model d} {K : Model a} {J : Model e}
variable {u : ∀ p : ℕ, [NeZero p] → Cycle (model r) p}
variable {F : Regular.Readout (model r)} {B : Regular.Readout (H J)} {ε : ℝ}
variable {π : G.Hom (model r)} {ψ : G.Hom (H J)}


def clockUniform (u : ∀ p : ℕ, [NeZero p] → Cycle (model r) p)
    (F : Regular.Readout (model r)) (B : Regular.Readout (H J)) (ε : ℝ) (G : Model d) :=
  ∀ (π : G.Hom (model r)) (ψ : G.Hom (H J)), Continuous π.toFun → Continuous ψ.toFun →
    ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p → ∀ g : Cycle G p,
      OnTick ψ g → bound u F B ε π ψ g

def clockCancellation (F : Regular.Readout (model r)) (B : Regular.Readout (H J)) :=
  ∀ {d : ℕ} {G : Model d} (π : G.Hom (model r)) (ψ : G.Hom (H J))
    (hπ : Continuous π.toFun) (hψ : Continuous ψ.toFun),
    (∀ x : Vec (dim r), ∃ y, tick J (ψ.toFun y) = 0 ∧ (model r).Agree 2 (π.toFun y) x) →
    (∫ x, mixed F B hπ hψ x ∂G.haar) = 0

lemma clock_generic (hu : JointFree u) (hc : clockCancellation F B) (hε : 0 < ε)
    (hπ : Continuous π.toFun) (hψ : Continuous ψ.toFun) :
    ∃ (T : Finset (Test G)) (P : ℕ), ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
      ∀ g : Cycle G p, Avoid T g.path → OnTick ψ g → bound u F B ε π ψ g := by
  rcases clock_dichotomy π ψ hπ hψ with ⟨l,c,hne,hl,he⟩|hs
  · obtain ⟨P,hP⟩ := joint_impossible hu hne hl he
    exact ⟨∅,P,fun p _ hp hm g _ ht hg => (hP p hp hm g ht hg).elim⟩
  obtain ⟨T,P,hP⟩ := distributed _ G (mixed F B hπ hψ) ε hε
  refine ⟨T,P,?_⟩
  intro p _ hp hm g hg _
  have h := hP p hp hm g hg
  rw [hc π ψ hπ hψ hs,sub_zero] at h
  exact mixed_bound h

lemma clock_hit (ih : ∀ {a : ℕ} (K : Model a), cost K < cost G → clockUniform u F B ε K)
    (hπ : Continuous π.toFun) (hψ : Continuous ψ.toFun) (L : Test G) :
    ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
      ∀ g : Cycle G p, L.hit g.path → OnTick ψ g → bound u F B ε π ψ g := by
  obtain ⟨a,K,ρ,N,hlt,hρ,hρg⟩ := L.reduce_hom
  obtain ⟨P,hP⟩ := ih K hlt (compose π ρ) (compose ψ ρ) (hπ.comp hρ) (hψ.comp hρ)
  refine ⟨max N P,?_⟩
  intro p _ hp hm g hg ht hs
  obtain ⟨g',he⟩ := hρg p hp ((le_max_left _ _).trans hm) g hg
  have hq (x : ZMod p) : (H J).project (ψ.toFun (g.rep x)) =
      (H J).project ((compose ψ ρ).toFun (g'.rep x)) :=
    (H J).project_eq.mpr (ψ.equiv (he x.val))
  simp only [hq]
  exact hP p hp ((le_max_right _ _).trans hm) g' (ht.down he) (hs.down he)

theorem clock_descend (hu : JointFree u) (hc : clockCancellation F B) (hε : 0 < ε)
    (G : Model d) : clockUniform u F B ε G := by
  suffices ∀ n, ∀ {e : ℕ} (K : Model e), cost K = n → clockUniform u F B ε K from this _ G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro d K hK π ψ hπ hψ
    obtain ⟨T,P,hT⟩ := clock_generic hu hc hε hπ hψ
    have hi {a : ℕ} (M : Model a) (hlt : cost M < cost K) : clockUniform u F B ε M :=
      ih _ (hlt.trans_eq hK) M rfl
    choose N hN using clock_hit hi hπ hψ
    refine ⟨max P (T.sup N),?_⟩
    intro p _ hp hm g
    by_cases hg : Avoid T g.path
    · exact hT p hp ((le_max_left _ _).trans hm) g hg
    unfold Avoid at hg
    push Not at hg
    obtain ⟨L,hL,he⟩ := hg
    have hn : N L ≤ p := (le_sup (f := N) hL).trans ((le_max_right _ _).trans hm)
    exact hN L p hp hn g he

#print axioms clock_generic
#print axioms clock_hit
#print axioms clock_descend

end Cyclic.Sharp.Obstruction.Joining
end
