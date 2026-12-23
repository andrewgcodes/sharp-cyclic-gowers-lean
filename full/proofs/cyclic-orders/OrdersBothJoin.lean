import OrdersBothDefects

/-! A second restriction on the other order of the
companion axes preserves the first after multiplying
the two positive orders. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open NearFour (Vec Lifts Freiman Realizes StableGrid)
open NearFour.Slope (alt4 Quad)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
namespace Refine
open TripleSlope (turn entry)
variable {p d n v : ℕ} [NeZero p] {X : ZMod p → Vec d} {D : Point (ZMod p) → Prop}


open Return.Anchored.Plan.Packet (point Panel)
open TripleSlope (companion entry)
open NearFour.Metric (Close)
open Joint.Scale (projected bundle)
open NearFour.ShortGrid (Coeff)
variable {i j l : Fin 3} {E G : Type} [NormedAddCommGroup E] [AddCommGroup G]
    {π : E →+ G} {g : ZMod p → ZMod p → G} {m : ℕ}

variable {a b c w r s : ℕ}

def Chosen (π : E →+ G) (m : ℕ) (D : Point (ZMod p) → Prop) (i : Fin 3)
    (g : ZMod p → ZMod p → G) :=
  Defect π m D i g ∧ Mirror π m D i g

theorem join
    (h₁ : ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^a ∧ ∃ T : Point (ZMod p) → Prop,
      (∀ z, T z → D z) ∧ eps v ≤ pr T ∧ Defect π m T i (fun x y => q • g x y))
    (h₂ : ∀ T : Point (ZMod p) → Prop, (∀ z, T z → D z) → eps v ≤ pr T →
      ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^b ∧ ∃ S : Point (ZMod p) → Prop,
        (∀ z, S z → T z) ∧ eps w ≤ pr S ∧ Mirror π s S i (fun x y => q • g x y)) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^(a+b) ∧ ∃ S : Point (ZMod p) → Prop,
      (∀ z, S z → D z) ∧ eps w ≤ pr S ∧ Chosen π (max (b+m) (a+s)) S i (fun x y => q • g x y) := by
  obtain ⟨q,hq,hq',T,hT,hp,hf⟩ := h₁
  obtain ⟨t,ht,ht',S,hS,hp',he⟩ := h₂ T hT hp
  refine ⟨q*t,Nat.mul_pos hq ht,(Nat.mul_le_mul hq' ht').trans_eq (pow_add ..).symm,S,
    fun z hz => hT z (hS z hz),hp',?_,?_⟩
  · intro z u hu
    rw [mul_comm q t]
    simp only [mul_smul]
    exact (hf.mono hS ht' z u hu).mono (pow_le_pow_right₀ (by norm_num) (le_max_left _ _))
  intro z u hu
  simp only [mul_smul]
  exact (scale (he z u hu) hq').mono (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))

#print axioms join
end Refine
end Cyclic.Orders.Joint.Response
end
