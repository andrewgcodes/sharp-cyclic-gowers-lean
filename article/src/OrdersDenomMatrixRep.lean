import OrdersDenomMatrixGroup
import OrdersDenomMatrixMetric
import OrdersShortRaw

/-! A continuous multiplicative representation with an integral
coordinate readout gives a filtered homomorphism into a unit-height
ordered model and a smooth lattice-preserving left inverse. -/

noncomputable section
namespace Cyclic.Orders.Nil.Tri
open Finset
open scoped Classical Matrix BigOperators
set_option autoImplicit false
variable {ι : Type} [Fintype ι]

open scoped ContDiff
variable [DecidableEq ι] {d : ℕ} {G : Model d} {w : ι → ℕ} {ρ : Vec d → Matrix ι ι ℝ}

theorem model_heights (w : ι → ℕ) (k : ℕ) (hw : ∀ a, w a ≤ k) :
    (model w k hw).Rationality 1 ∧ (model w k hw).PresentationHeight 1 :=
  (raw w k hw).heights (unit_comm w k hw)

namespace Rep
variable (h : Rep G w ρ)

abbrev model : Model (dim w) := Tri.model w G.step h.degree

theorem step : h.model.step = G.step := rfl

theorem heights : h.model.Rationality 1 ∧ h.model.PresentationHeight 1 :=
  model_heights w G.step h.degree

def hom : G.Hom h.model where
  toFun x := coordinates w G.step h.degree (ρ x)
  mul x y := by
    apply matrix_inj w G.step h.degree
    rw [matrix_mul,h.mul,matrix_coordinates w G.step h.degree (h.shape x),
      matrix_coordinates w G.step h.degree (h.shape y)]
    rw [← h.mul,matrix_coordinates w G.step h.degree (h.shape _)]
  level n x hx := by
    rw [matrix_level,matrix_coordinates w G.step h.degree (h.shape _)]
    exact h.level n x hx
  lattice x hx := by
    rw [matrix_integral w G.step h.degree,matrix_coordinates w G.step h.degree (h.shape _)]
    exact h.lattice x hx

theorem matrix_hom (x : Vec d) :
    matrix w G.step h.degree (h.hom.toFun x) = ρ x :=
  matrix_coordinates _ _ _ (h.shape x)

theorem continuous : Continuous h.hom.toFun :=
  (raw w G.step h.degree).decode_continuous.comp
    (continuous_pi (fun j => h.cont (order w j).val.1 (order w j).val.2))

include h in
theorem has_keys : ∃ σ : Fin d → Fin (dim w), ∀ i x, pack w (ρ x) (σ i) = x i := by
  choose a b hab hv using h.recover
  exact ⟨fun i => key w (a i) (b i) (hab i),fun i x => by
    rw [pack_key w _ (hab i),hv]⟩

def left : Vec (dim w) → Vec d :=
  fun z i => (raw w G.step h.degree).encode z (h.has_keys.choose i)

theorem retraction : Retraction h.hom h.left := by
  refine ⟨h.continuous,?_,?_,?_⟩
  · apply contDiff_pi.mpr
    intro i
    exact (contDiff_apply ℝ ℝ _).comp (raw w G.step h.degree).encode_smooth
  · intro x
    funext i
    change (raw w G.step h.degree).encode
      ((raw w G.step h.degree).decode (pack w (ρ x))) (h.has_keys.choose i) = x i
    rw [Raw.encode_decode,h.has_keys.choose_spec]
  · exact fun z hz i => (raw w G.step h.degree).encode_integral hz _

theorem lattice_iff (x : Vec d) : integral (h.hom.toFun x) ↔ integral x :=
  ⟨fun hx => h.retraction.detects hx,h.hom.lattice x⟩

theorem equiv_iff (x y : Vec d) :
    h.model.EquivMod (h.hom.toFun x) (h.hom.toFun y) ↔ G.EquivMod x y :=
  h.retraction.equiv_iff x y

theorem hom_injective : Function.Injective h.hom.toFun :=
  Function.LeftInverse.injective h.retraction.left

#print axioms model_heights
#print axioms hom
#print axioms retraction
#print axioms equiv_iff
end Rep
end Cyclic.Orders.Nil.Tri
end
