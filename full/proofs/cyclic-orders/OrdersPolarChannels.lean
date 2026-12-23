import OrdersPolarSweep

/-! Index the mixed products by the retained lists.
The observation space is restricted to the actual heavy
triples, while each product is defined on all inputs. -/
noncomputable section
namespace Cyclic.Orders.Joint.Polarize
open Finset Gowers Cyclic.Orders.Flag Cyclic.Orders.Flag.Diag
open NearFour (Vec)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r m : ℕ}
open NearFour (BiAffine)
variable {l s : ℕ}
open Response (Point MeasuredGraph toSteps)
open Response.TripleSlope (entry companion)
open Response.Refine (left right)
open NearFour (Freiman)
open NearFour.Exact (Tri Extends)
variable [Fact (Nat.Prime p)] [Tall.Scale] {A B C L t d : ℕ} {f : ZMod p → ℝ}
    (G : MeasuredGraph f A B C L t) (Z : ZMod p → Vec d)
open NearFour.Slope (Y)
open Response (Sheet SlopeRow contractLin)
open NearFour.Exact.KernelGrid (cast)



abbrev Channel :=
  Σ i : Fin 3, Fin G.S.d × (Fin (G.H i).C.q ⊕ (Fin (G.H i).C.q ⊕ Fin (G.H i).C.k))

def component : Channel G → Point (ZMod p) → ℝ
  | ⟨i,j,.inl a⟩ => productEntry G i j (fun x y => (G.H i).C.θ x y a)
  | ⟨i,j,.inr (.inl a)⟩ => productEntry G i j (fun x y => ((G.H i).C.w x y a:ℝ))
  | ⟨i,j,.inr (.inr a)⟩ => productEntry G i j (fun x y => ((G.H i).C.z x y a:ℝ))

abbrev Signals := {h // G.T h} → ℝ

def observe : (Point (ZMod p) → ℝ) →ₗ[ℝ] Signals G :=
  LinearMap.pi fun h => sweep G h.val

def synthesis : (Tri d × (Channel G → ℝ)) →ₗ[ℝ] Signals G :=
  (LinearMap.pi (fun h : {h // G.T h} => average (Z ∘ h.val))).coprod
    (Fintype.linearCombination ℝ (fun i => observe G (component G i)))

def represents : Submodule ℝ (Point (ZMod p) → ℝ) :=
  (LinearMap.range (synthesis G Z)).comap (observe G)

lemma represents_one (i : Channel G) : component G i ∈ represents G Z := by
  refine ⟨(0,Pi.single i 1),?_⟩
  rw [synthesis,LinearMap.coprod_apply,map_zero,zero_add]
  simp [Fintype.linearCombination_apply,Pi.single_apply,ite_smul]

lemma represents_all : Contains G Z (represents G Z) := by
  refine ⟨?_,fun i j a => represents_one G Z ⟨i,j,.inl a⟩,
    fun i j a => represents_one G Z ⟨i,j,.inr (.inl a)⟩,
    fun i j a => represents_one G Z ⟨i,j,.inr (.inr a)⟩⟩
  intro P hp
  obtain ⟨T,hT⟩ := plain_read G Z hp
  refine ⟨(T,0),?_⟩
  rw [synthesis,LinearMap.coprod_apply,map_zero,add_zero]
  exact funext fun h => (hT h.val h.property).symm

#print axioms represents_one
#print axioms represents_all

end Cyclic.Orders.Joint.Polarize
end
