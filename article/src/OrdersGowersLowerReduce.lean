import OrdersGowersLowerHaar
import OrdersControlReduce

/-! A hit on a fixed resonance test descends both maps at once.
The finitely many resulting thresholds can be bounded uniformly. -/
noncomputable section
namespace Cyclic.Orders.Nil.Lower.Joining
open Balance Sharp.Vertical MeasureTheory Finset
open Sharp (Z)
open scoped ComplexConjugate Classical BigOperators
set_option autoImplicit false
variable {a d e m r p : ℕ} {G : Model d} {H : Model a} {J : Model e}
variable {u : ∀ p : ℕ, [NeZero p] → Cycle (model m r) p}
variable {F : (model m r).Readout} {B : J.Readout} {ε : ℝ}


lemma hit (ih : ∀ {a : ℕ} (H : Model a), cost H < cost G → uniform u F B ε H)
    {π : G.Hom (model m r)} {ψ : G.Hom J} (hπ : Continuous π.toFun) (hψ : Continuous ψ.toFun)
    (L : Test G) :
    ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
      ∀ g : Cycle G p, L.hit g.path → bound u F B ε π ψ g := by
  obtain ⟨a,H,ρ,N,_,hlt,hρ,hρg⟩ := L.reduce_hom
  obtain ⟨P,hP⟩ := ih H hlt (compose π ρ) (compose ψ ρ) (hπ.comp hρ) (hψ.comp hρ)
  refine ⟨max N P,?_⟩
  intro p _ hp hm g hg hs
  obtain ⟨g',he⟩ := hρg p hp ((le_max_left _ _).trans hm) g hg
  have ht (x : ZMod p) : J.project (ψ.toFun (g.rep x)) =
      J.project ((compose ψ ρ).toFun (g'.rep x)) := J.project_eq.mpr (ψ.equiv (he x.val))
  simp only [ht]
  exact hP p hp ((le_max_right _ _).trans hm) g' (hs.down he)

theorem descend (hu : Free u) (hf : Pure m r F) (hε : 0 < ε) (B : J.Readout)
    (hd : ∀ {d : ℕ} {G : Model d} (π : G.Hom (model m r)) (ψ : G.Hom J),
      Continuous π.toFun → Continuous ψ.toFun →
      (∃ l, Horizontal (model m r) l ∧ ∀ x, pairing l (π.toFun x) = 0) ∨
        ∀ c, ∃ x, π.toFun x = center m r c ∧ ψ.toFun x = 0)
    (G : Model d) : uniform u F B ε G := by
  suffices ∀ n, ∀ {e : ℕ} (K : Model e), cost K = n → uniform u F B ε K from this _ G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro d K hK π ψ hπ hψ
    obtain ⟨T,P,hT⟩ := generic (B := B) hu hf hε hπ hψ (hd π ψ hπ hψ)
    have hi {a : ℕ} (H : Model a) (hlt : cost H < cost K) : uniform u F B ε H :=
      ih _ (hlt.trans_eq hK) H rfl
    choose N hN using hit hi hπ hψ
    refine ⟨max P (T.sup N),?_⟩
    intro p _ hp hm g
    by_cases hg : Avoid T g.path
    · exact hT p hp ((le_max_left _ _).trans hm) g hg
    unfold Avoid at hg
    push Not at hg
    obtain ⟨L,hL,he⟩ := hg
    have hn : N L ≤ p := (le_sup (f := N) hL).trans ((le_max_right _ _).trans hm)
    exact hN L p hp hn g he

#print axioms hit
#print axioms descend

end Cyclic.Orders.Nil.Lower.Joining
end
