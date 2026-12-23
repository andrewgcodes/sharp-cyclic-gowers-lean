import OrdersUnitsDefs

noncomputable section
namespace Cyclic.Orders.Nil.Interleaved
open Cyclic.Sharp.Vertical
set_option autoImplicit false
variable {ι : Type} [Fintype ι] {d : ι → ℕ} (G : ∀ i, Model (d i))

def readQ (i : ι) : VecQ (dim d) →ₗ[ℚ] VecQ (d i) where
  toFun x := fun j => x (key G i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma readQ_apply (i : ι) (x : VecQ (dim d)) (j : Fin (d i)) :
    readQ G i x j = x (key G i j) := rfl

def packQ : (∀ i, VecQ (d i)) →ₗ[ℚ] VecQ (dim d) where
  toFun x := fun k => x (order G k).1 (order G k).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma readQ_packQ (x : ∀ i, VecQ (d i)) (i : ι) :
    readQ G i (packQ G x) = x i := by
  funext j
  change x (order G (key G i j)).1 (order G (key G i j)).2 = x i j
  rw [key,Equiv.apply_symm_apply]

lemma ext_readQ {x y : VecQ (dim d)} (h : ∀ i, readQ G i x = readQ G i y) :
    x = y := funext (all_keys G (fun i j => congrFun (h i) j))

lemma readQ_layer (x : VecQ (dim d)) (n : ℕ) :
    x ∈ (model G).layerQ n ↔ ∀ i, readQ G i x ∈ (G i).layerQ n := by
  constructor
  · exact fun h i j hj => h (key G i j) (by simpa only [model,weight_key])
  intro h
  refine all_keys G ?_
  intro i j hj
  exact h i j (by simpa only [model,weight_key] using hj)

lemma continuous_projection (i : ι) : Continuous (projection G i).toFun :=
  continuous_pi fun _ => continuous_apply _

lemma projection_logQ (i : ι) (h : Continuous (projection G i).toFun) :
    (projection G i).logQ h = readQ G i := by
  let l : Vec (dim d) →ₗ[ℝ] Vec (d i) :=
    { toFun := (projection G i).toFun
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply LinearMap.ext
  intro x
  apply BCH.rat_injective
  rw [← extendQ_apply,Model.Hom.extend_logQ]
  change fderiv ℝ l.toContinuousLinearMap 0 (realQ x) = _
  rw [ContinuousLinearMap.fderiv]
  rfl

lemma readQ_weight (i : ι) (m : ℚ) (x : VecQ (dim d)) :
    readQ G i (fun j => m^(model G).w j * x j) =
      fun j => m^(G i).w j * readQ G i x j := by
  funext j
  simp only [readQ_apply,model,weight_key]

#print axioms projection_logQ
#print axioms readQ_layer
end Cyclic.Orders.Nil.Interleaved
end
