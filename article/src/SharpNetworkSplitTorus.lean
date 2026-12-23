import SharpNetworkSplitReal

/-! The integral coordinate changes descend to the tori. Translation
invariance determines both normalized Haar measures by Fubini. -/

noncomputable section
namespace Cyclic.Sharp
open Finset MeasureTheory
open scoped Classical Pointwise BigOperators Matrix
set_option autoImplicit false
variable {d m r s : ℕ} {M : Matrix (Fin m) (Fin d) ℤ}

namespace Split
variable (u : Split M)

open Ext

lemma split_rep (a : RealSpace d) :
    rep (torus a) + cast (floorTuple a) = a := by
  funext i
  simp only [Pi.add_apply,rep_torus,cast,sub_add_cancel]

lemma torus_cast (x : Z d) : torus (cast x) = 0 := torus_int _

def torusFwd (x : Torus d) : Torus M.rank × Torus (d-M.rank) :=
  (torus (u.realEquiv (rep x)).1, torus (u.realEquiv (rep x)).2)

def torusBack (x : Torus M.rank × Torus (d-M.rank)) : Torus d :=
  torus (u.realEquiv.symm (rep x.1,rep x.2))

lemma forward_real (a : RealSpace d) :
    u.torusFwd (torus a) = (torus (u.realEquiv a).1,torus (u.realEquiv a).2) := by
  have he := congrArg u.realEquiv (split_rep a)
  rw [map_add,real_cast] at he
  unfold torusFwd
  conv_rhs => rw [← he]
  simp only [Prod.fst_add,Prod.snd_add,torus_add,torus_cast,add_zero]

lemma backward_real (a : RealSpace M.rank) (b : RealSpace (d-M.rank)) :
    u.torusBack (torus a,torus b) = torus (u.realEquiv.symm (a,b)) := by
  have he : (rep (torus a),rep (torus b)) + (cast (floorTuple a),cast (floorTuple b)) = (a,b) :=
    Prod.ext (split_rep a) (split_rep b)
  rw [torusBack]
  conv_rhs => rw [← he,map_add,real_cast_symm,torus_add,torus_cast,add_zero]

def torusEquiv : Torus d ≃+ Torus M.rank × Torus (d-M.rank) where
  toFun := u.torusFwd
  invFun := u.torusBack
  left_inv := by
    intro x
    rw [torusFwd,backward_real,Prod.mk.eta,u.realEquiv.symm_apply_apply,torus_rep]
  right_inv := by
    intro y
    rw [torusBack,forward_real,u.realEquiv.apply_symm_apply,torus_rep,torus_rep]
  map_add' := by
    intro x y
    have he : x+y = torus (rep x + rep y) := by rw [torus_add,torus_rep,torus_rep]
    change u.torusFwd (x+y) = u.torusFwd x + u.torusFwd y
    rw [he,forward_real,map_add]
    simp only [torusFwd,Prod.fst_add,Prod.snd_add,torus_add,Prod.mk_add_mk]

theorem torus_real (a : RealSpace d) :
    u.torusEquiv (torus a) = (torus (u.realEquiv a).1,torus (u.realEquiv a).2) :=
  u.forward_real a

theorem torus_real_symm (a : RealSpace M.rank) (b : RealSpace (d-M.rank)) :
    u.torusEquiv.symm (torus a,torus b) = torus (u.realEquiv.symm (a,b)) :=
  u.backward_real a b

theorem measurable_torusEquiv : Measurable u.torusEquiv := by
  have h := u.realEquiv.toLinearMap.continuous_of_finiteDimensional.measurable.comp (measurable_rep d)
  exact ((measurable_torus _).comp h.fst).prodMk ((measurable_torus _).comp h.snd)

theorem measurable_torusEquiv_symm : Measurable u.torusEquiv.symm := by
  have h := u.realEquiv.symm.toLinearMap.continuous_of_finiteDimensional.measurable
  exact (measurable_torus _).comp (h.comp (((measurable_rep _).comp measurable_fst).prodMk
    ((measurable_rep _).comp measurable_snd)))

lemma unique_prob {X : Type} [MeasurableSpace X] [AddCommGroup X] [MeasurableAdd₂ X]
    (ρ ν : Measure X) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    [ρ.IsAddLeftInvariant] [ν.IsAddLeftInvariant] : ρ = ν := by
  apply Measure.ext
  intro S hS
  let T := (fun x : X × X => x.1 + x.2) ⁻¹' S
  have hm : MeasurableSet T := measurable_add hS
  have ht := (Measure.prod_apply (μ := ρ) (ν := ν) hm).symm.trans
    (Measure.prod_apply_symm hm)
  have h₁ (x : X) : ν (Prod.mk x ⁻¹' T) = ν S := measure_preimage_add ν x S
  have h₂ (y : X) : ρ ((fun x => (x,y)) ⁻¹' T) = ρ S := by
    change ρ ((fun x => x + y) ⁻¹' S) = _
    simp only [add_comm _ y]
    exact measure_preimage_add ρ y S
  simp only [h₁,h₂,lintegral_const,measure_univ,mul_one] at ht
  exact ht.symm

theorem torus_haar :
    MeasurePreserving u.torusEquiv (haar d) ((haar M.rank).prod (haar (d-M.rank))) := by
  have hm := u.measurable_torusEquiv
  let _ : IsProbabilityMeasure ((haar d).map u.torusEquiv) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  let _ : ((haar d).map u.torusEquiv).IsAddLeftInvariant :=
    isAddLeftInvariant_map u.torusEquiv.toAddHom hm u.torusEquiv.surjective
  let _ : ((haar M.rank).prod (haar (d-M.rank))).IsAddLeftInvariant :=
    Measure.prod.instIsAddHaarMeasure (haar M.rank) (haar (d-M.rank)) |>.toIsAddLeftInvariant
  let _ : MeasurableAdd₂ (Torus M.rank × Torus (d-M.rank)) := ⟨by
    exact (measurable_fst.fst.add measurable_snd.fst).prodMk
      (measurable_fst.snd.add measurable_snd.snd)⟩
  exact ⟨hm,unique_prob _ _⟩

def torusMeas : Torus d ≃ᵐ Torus M.rank × Torus (d-M.rank) :=
  ⟨u.torusEquiv.toEquiv,u.measurable_torusEquiv,u.measurable_torusEquiv_symm⟩

theorem torus_haar_symm :
    MeasurePreserving u.torusEquiv.symm ((haar M.rank).prod (haar (d-M.rank))) (haar d) :=
  MeasurePreserving.symm u.torusMeas u.torus_haar

#print axioms torusEquiv
#print axioms torus_haar
#print axioms torus_haar_symm

end Split
end Cyclic.Sharp
end
