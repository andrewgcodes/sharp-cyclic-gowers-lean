import OrdersLowerCover
import OrdersLowerCube
import OrdersPartnersLower
import OrdersGowersLower
import OrdersCoordLowerFree
import SharpObstructionUniform

/-! A single family works against polynomial morphisms of all
fixed complexity bounds. The translated finite nets are needed because
the competing morphism may start at any point. -/
noncomputable section
namespace Cyclic.Orders.Nil.Lower
open Balance Finset
open scoped Classical BigOperators NNReal ComplexConjugate
set_option autoImplicit false
variable {m r d D p : ℕ}
variable {u : ∀ p : ℕ, [NeZero p] → Cycle (model m r) p}

abbrev Family := ∀ p : ℕ, [NeZero p] → ZMod p → ℂ

def MorphismTest (G : Model d) (L : ℝ≥0) (ε : ℝ) (f : Family) (p : ℕ) : Prop :=
  ∀ [NeZero p], ∀ g : ZMod p → Vec d, G.Polynomial g → ∀ F : G.Space → ℂ,
    (∀ x, ‖F x‖ ≤ 1) → LipschitzWith L F →
      ‖𝔼 x, f p x * conj (F (G.project (g x)))‖ ≤ ε

def Cancels (D : ℕ) (f : Family) : Prop :=
  ∀ d, d < D → ∀ G : Model d, ∀ (L : ℝ≥0) (ε : ℝ), 0 < ε → ∃ P : ℕ,
    ∀ p, Nat.Prime p → P ≤ p → MorphismTest G L ε f p

theorem signal_cancels (hm : 1 ≤ m) (hr : 1 ≤ r) (hu : Free u) :
    Cancels (dim m r) (fun p _ => signal m r (u p)) := by
  intro d hd J L ε he
  have hη : 0 < ε/3 := by positivity
  obtain ⟨F,Q,hpure,h1,happrox⟩ := pure_approx m r hη
  obtain ⟨S,hS⟩ := morphism_cover J L hη
  choose P hP using fun B => mixed_small hm hr hu hpure J hd B hη
  refine ⟨max Q (S.sup P),?_⟩
  intro p hp ht _ g hg B hb hL
  obtain ⟨A,ha,v,hv⟩ := hS p g hg B hb hL
  have hpa := hP A p hp ((le_sup (f := P) ha).trans (le_of_max_le_right ht)) v
  have herror := happrox p hp (le_of_max_le_left ht) (u p)
  have h := Sharp.Obstruction.compare_pairing (signal m r (u p))
    (fun x => F ((model m r).project ((u p).rep x)))
    (fun x => B (J.project (g x))) (fun x => A (J.project (v.rep x))) (fun _ => hb _)
    (fun _ => h1 _) herror hv hpa
  exact h.trans (by linarith)

variable {f : Family}

theorem Cancels.uniform (h : Cancels D f) (k M : ℕ) (L : ℝ≥0) {ε : ℝ} (he : 0 < ε) :
    ∃ P : ℕ, ∀ p, Nat.Prime p → P ≤ p → ∀ d, d < D → ∀ G : Model d,
      G.step ≤ k → G.PresentationHeight M → MorphismTest G L ε f p := by
  choose P hP using fun i : Fin (k+1) =>
    uniform_models (D := D) (k := i.val) (M := M)
      (fun _ G => MorphismTest G L ε f) (fun d hd G => h d hd G L ε he)
  refine ⟨univ.sup P,?_⟩
  intro p hp ht d hd G hs hG _ g
  let i : Fin (k+1) := ⟨G.step,Nat.lt_succ_of_le hs⟩
  exact hP i p hp ((le_sup (f := P) (mem_univ i)).trans ht) d hd G rfl hG g

theorem lower_family (m r : ℕ) (hm : 1 ≤ m) (hr : 1 ≤ r) :
    ∃ f : Family, (∀ p [NeZero p], ∀ x, ‖f p x‖ = 1) ∧
      (∀ p [NeZero p], (1/4:ℝ)^(m*r) ≤ Gowers.U (m+2) (f p)) ∧
      Cancels (dim m r) f := by
  obtain ⟨u,hu⟩ := free_cycles (model m r)
  let f : Family := fun p _ => if Odd p then signal m r (u p) else fun _ => 1
  refine ⟨f,?_,?_,?_⟩
  · intro p _ x
    unfold f
    split
    · exact signal_norm _ _
    · exact norm_one
  · intro p _
    unfold f
    split
    · next hodd => exact signal_lower hodd _
    · rw [Gowers.U_const,norm_one]
      exact pow_le_one₀ (by norm_num) (by norm_num)
  · intro d hd J L ε he
    obtain ⟨P,hP⟩ := signal_cancels hm hr hu d hd J L ε he
    refine ⟨max P 3,?_⟩
    intro p hp ht _ g
    have hodd := hp.odd_of_ne_two (by omega)
    simpa only [f,if_pos hodd] using hP p hp (le_of_max_le_left ht) g

#print axioms signal_cancels
#print axioms Cancels.uniform
#print axioms lower_family
end Cyclic.Orders.Nil.Lower
end
