import OrdersArrayLiftPlacement

/-! One common group and three commuting generators
realize all requested translates. Each readout agrees with
the old invariant decoder at the actual translated positions. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
variable {G : Model d} {X Y : Sample m → Vec d}
variable {P Q : MvPolynomial (Fin m) ℝ}
variable {x : Vec d}
variable {I : Sample m → Vec d} {z : Sample m} {K : ℝ}
open Rebase (Low ClockTriple word visit)
variable {e N p L : ℕ} {H : Model e} {φ : Vec d → Vec e} {a b c : Vec d}
  {R : Sample m → Vec e → Vec d} {F : Vec d → ℂ}
variable {f : Sample m → ℝ}
variable {a' b' c' : Vec d}
variable {ι : Type} {v : ι → ZMod N} {u : ι → Low p}


theorem placed_visit [NeZero N] [NeZero p] (D : Placement m n v u)
    (hl : IntegerLaw G) (hs : SignedAxes G) (hp : profile G.w G.step A n)
    (hk : 1 ≤ G.step) (hn : 1 ≤ n) (hm : m ≤ A*n)
    (ht : ClockTriple N p G a b c) (hF : G.Decoder 1 1 F) :
    ∃ e ≤ layerCost G.step A*n^(G.step-1), ∃ H : Model e, H.step = G.step ∧
      H.Realized ∧ H.Rationality 1 ∧ H.PresentationHeight 1 ∧
      IntegerLaw H ∧ SignedAxes H ∧ profile H.w G.step (layerCost G.step A) n ∧
      ∃ a' b' c', ClockTriple N p H a' b' c' ∧
      ∃ W : ι → Vec e → ℂ, (∀ i, H.Decoder 1 ((2:ℝ)^(chainRate G.step A*n)) (W i)) ∧
        ∀ i (t : ZMod N) (z : Low p),
          W i (visit H a' b' c' t z) = F (visit G a b c (t+v i) (z+u i)) := by
  obtain ⟨e,he,H,hk',hH,h₁,h₂,hInt,hAxes,hp',φ,R,hφ,hR⟩ :=
    periodic_array hl hs (D.filtered G a b c) hp hk hn hm
  refine ⟨e,he,H,hk',hH,h₁,h₂,hInt,hAxes,hp',φ a,φ b,φ c,hφ.triple ht,
    fun i => F ∘ R (D.digits i),fun i => hR.decoder (D.integral i) (D.box i) hF,?_⟩
  intro i t z
  exact (hR.joint hφ (D.integral i) (D.box i) hF.invariant a b c t z).trans
    (D.actual ht hF.invariant i t z)

#print axioms placed_visit

end Cyclic.Orders.Joint.ArrayLift
end
