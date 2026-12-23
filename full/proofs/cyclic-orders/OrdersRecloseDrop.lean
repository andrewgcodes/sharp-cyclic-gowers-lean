import OrdersRecloseKernel

/-! An exact kernel cut strictly decreases the
dimension whenever the tested image contains a nonzero
element. All possible probes may be indexed by an infinite
type. -/
noncomputable section
namespace Cyclic.Orders.Joint.Reclose
open Finset Module
open NearFour (Vec)
open Coord (integral)
open NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

open scoped Matrix
open Denom.Exact (ev)
open NearFour.Exact.KernelGrid (cast cast_integral cast_surj)
variable {d n p : ℕ} {I : Type} {a : I → Fin d → ℤ}
variable {X Y H : Type} [Fact (Nat.Prime p)] [AddCommGroup Y]
    [Module (ZMod p) Y] [FiniteDimensional (ZMod p) Y]
    {b M : ℕ} (f : X → Y) (L : I → Y →ₗ[ZMod p] ZMod p) (pass : H → X → Prop)


def spectrum (U : Set X) (i : I) : Finset (ZMod p) :=
  univ.filter fun a => ∃ x ∈ U, L i (f x) = a

def settled (M : ℕ) (U : Set X) :=
  ∀ i, (spectrum f L U i).card ≤ M → ∀ x ∈ U, L i (f x) = 0

def testSpace (U : Set X) := Submodule.span (ZMod p) (f '' U)

def testKernel (U : Set X) (i : I) := {x | x ∈ U ∧ L i (f x) = 0}

lemma kernel_drop {U : Set X} {i : I} {x : X} (hx : x ∈ U) (hne : L i (f x) ≠ 0) :
    finrank (ZMod p) (testSpace (p:=p) f (testKernel f L U i)) <
      finrank (ZMod p) (testSpace (p:=p) f U) := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine ⟨Submodule.span_mono (Set.image_mono fun _ h => h.1),?_⟩
  intro he
  have hk : testSpace (p:=p) f (testKernel f L U i) ≤ (L i).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    exact LinearMap.mem_ker.mpr hy.2
  exact hne (LinearMap.mem_ker.mp (hk (he (Submodule.subset_span ⟨x,hx,rfl⟩))))

#print axioms kernel_drop

end Cyclic.Orders.Joint.Reclose
end
