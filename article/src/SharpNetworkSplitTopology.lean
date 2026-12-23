import SharpNetworkSplitFreq

/-! Continuity of the torus splitting and of its kernel parametrization.
Although the auxiliary section is discontinuous, the maps on the real
covers descend through open quotient maps. -/

noncomputable section
namespace Cyclic.Sharp
open Finset MeasureTheory
open scoped Classical Pointwise BigOperators Matrix
set_option autoImplicit false
variable {d m r s : ℕ} {M : Matrix (Fin m) (Fin d) ℤ}

namespace Split
variable (u : Split M)

open Ext

lemma torus_cont (d : ℕ) : Continuous (torus (d := d)) :=
  continuous_pi fun i => (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_apply i)

lemma torus_open (d : ℕ) : IsOpenMap (torus (d := d)) := by
  let f := fun _ : Fin d => ((↑) : ℝ → UnitAddCircle)
  have ho (i : Fin d) : IsOpenMap (f i) :=
    QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples (1:ℝ))
  have hs (i : Fin d) : Function.Surjective (f i) :=
    fun x => ⟨(AddCircle.equivIco 1 0 x).val,AddCircle.coe_equivIco⟩
  exact IsOpenMap.piMap ho (Filter.Eventually.of_forall hs)

lemma torus_onto (d : ℕ) : Function.Surjective (torus (d := d)) :=
  fun x => ⟨rep x,torus_rep _⟩

theorem continuous_torusEquiv : Continuous u.torusEquiv := by
  rw [((torus_open d).isQuotientMap (torus_cont d) (torus_onto d)).continuous_iff]
  have he : u.torusEquiv ∘ torus =
      Prod.map torus torus ∘ u.realEquiv := funext u.torus_real
  rw [he]
  exact ((torus_cont _).prodMap (torus_cont _)).comp
    u.realEquiv.toLinearMap.continuous_of_finiteDimensional

theorem continuous_torusEquiv_symm : Continuous u.torusEquiv.symm := by
  have ho := (torus_open M.rank).prodMap (torus_open (d-M.rank))
  have hc := (torus_cont M.rank).prodMap (torus_cont (d-M.rank))
  have hs := (torus_onto M.rank).prodMap (torus_onto (d-M.rank))
  rw [(ho.isQuotientMap hc hs).continuous_iff]
  have he : u.torusEquiv.symm ∘ Prod.map torus torus =
      torus ∘ u.realEquiv.symm := funext (fun x => u.torus_real_symm x.1 x.2)
  rw [he]
  exact (torus_cont _).comp u.realEquiv.symm.toLinearMap.continuous_of_finiteDimensional

def torusIso : Torus d ≃ₜ+ Torus M.rank × Torus (d-M.rank) :=
  ⟨u.torusEquiv,u.continuous_torusEquiv,u.continuous_torusEquiv_symm⟩

theorem continuous_kernelTorus : Continuous u.kernelTorus :=
  u.continuous_torusEquiv_symm.comp (continuous_const.prodMk continuous_id)

#print axioms torusIso
#print axioms continuous_kernelTorus

end Split
end Cyclic.Sharp
end
