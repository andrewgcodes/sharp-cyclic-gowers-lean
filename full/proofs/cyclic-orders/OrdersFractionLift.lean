import OrdersFractionCompletion

/-! Transfer an arbitrary hereditary pair
conclusion from a popular portion of the projected pairs
back to the original triples. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Vec Lifts Freiman Separate)
open NearFour.Exact.Pivot (axis expansion)
open NearFour.Slope (Y read Quad alt4)
open TripleSlope (companion entry)
open Coord (integral)
open Denom.Exact (ev)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n r q a : ℕ} {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}
    (S : Sheet p)
open Refine (shadow)
open TripleSlope (turn)
open Return.Anchored.Plan.Packet (point)
variable {S} [NeZero p] {i : Fin 3} {v m : ℕ} {E : Point (ZMod p) → Prop}
    {T : ZMod p × ZMod p → Prop}


theorem lift_pairs (i : Fin 3) (hd : eps n ≤ pr D)
    (P : (ZMod p × ZMod p → Prop) → Prop)
    (mono : ∀ T T' : ZMod p × ZMod p → Prop, (∀ x, T' x → T x) → P T → P T')
    (cut : ∀ T : ZMod p × ZMod p → Prop, (∀ x : ZMod p × ZMod p, T x → shadow D i x.1 x.2) →
      eps (n+1) ≤ pr T → ∃ E : ZMod p × ZMod p → Prop, (∀ x, E x → T x) ∧ eps m ≤ pr E ∧ P E) :
    ∃ E, (∀ x, E x → D x) ∧ eps (m+(n+1)) ≤ pr E ∧ P (fun x => shadow E i x.1 x.2) := by
  let A := supportedPairs D i (n+1)
  have h₀ : ∀ x : ZMod p × ZMod p, A x → shadow D i x.1 x.2 :=
    fun _ h => supportedPairs.inside h
  obtain ⟨T,hT,ht,hP⟩ := cut A h₀ (completion_mass i hd)
  exact ⟨onPairs D i T,fun _ h => h.1,onPairs.mass hT ht,
    mono T _ (fun x h => onPairs.support x.1 x.2 h) hP⟩

omit [NeZero p] in
lemma shadow_mono (he : ∀ x, E x → D x) (i : Fin 3) (x : ZMod p × ZMod p) :
    shadow E i x.1 x.2 → shadow D i x.1 x.2 := by
  rintro ⟨y,hy⟩
  exact ⟨y,he _ hy⟩

#print axioms lift_pairs
#print axioms shadow_mono

end Cyclic.Orders.Joint.Response
end
