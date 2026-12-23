import OrdersDescentAxis

/-! The next direction can be sampled by adding independent Haar
variables to its lower endpoints. This avoids a choice of enumeration
of the edges or of the unused coordinates. -/
noncomputable section
namespace Cyclic.Orders.Nil.Central
open MeasureTheory Finset Model
open Cyclic.Sharp (Torus haar)
open scoped Classical BigOperators
set_option autoImplicit false

variable {a k d t : ℕ} {G : Model d}
attribute [local instance] Noise.vertexBorel Noise.edgeBorel cubeBorel

def maskOn (S : Finset (Fin a)) (z : EdgeNoise a t) (w : Vertex a) :=
  ∑ i ∈ S, z i (w.erase i)

lemma maskOn_cont (S : Finset (Fin a)) :
    Continuous (maskOn (t := t) S) := by
  apply continuous_pi
  intro w
  exact continuous_finsetSum _ fun i _ => (continuous_apply _).comp (continuous_apply _)

def refresh (i : Fin (k+1)) (u : Vertex k → Torus t) : EdgeNoise (k+1) t :=
  fun j w => if j = i then u (eraseAt i w) else 0

lemma refresh_cont (i : Fin (k+1)) : Continuous (refresh (t := t) i) := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro w
  unfold refresh
  split
  · exact continuous_apply _
  · exact continuous_const

lemma updated {i : Fin (k+1)} {S : Finset (Fin (k+1))} (hi : i ∉ S)
    (z : EdgeNoise (k+1) t) (u : Vertex k → Torus t) :
    maskOn (insert i S) (refresh i u + z) =
      along i (maskOn S z) (side₀ i (z i) + u) := by
  funext w
  have hr : maskOn S (refresh i u + z) w = maskOn S z w := by
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ≠ i := fun he => hi (he ▸ hj)
    simp [refresh,hj']
  have her : eraseAt i (w.erase i) = eraseAt i w := by
    rw [← lower_eraseAt i w, eraseAt_lower]
  rw [maskOn, sum_insert hi]
  change (refresh i u + z) i (w.erase i) + maskOn S (refresh i u + z) w = _
  rw [hr]
  simp only [Pi.add_apply, refresh, if_true, her, along, side₀, Function.comp_apply, lower_eraseAt]
  abel

lemma along_cont (i : Fin (k+1)) (S : Finset (Fin (k+1))) :
    Continuous (Function.uncurry fun (z : EdgeNoise (k+1) t) u => along i (maskOn S z) u) := by
  apply continuous_pi
  intro w
  exact ((continuous_apply w).comp ((maskOn_cont S).comp continuous_fst)).add
    ((continuous_apply (eraseAt i w)).comp continuous_snd)

theorem integrate_refresh {i : Fin (k+1)} {S : Finset (Fin (k+1))} (hi : i ∉ S)
    (P : (Vertex (k+1) → Torus t) → ℂ) (hP : Continuous P) :
    (∫ z, P (maskOn (insert i S) z) ∂edgeHaar (k+1) t) =
      ∫ z, ∫ u, P (along i (maskOn S z) u) ∂vertexHaar k t ∂edgeHaar (k+1) t := by
  let : Measure.IsAddHaarMeasure (vertexHaar k t) := Measure.pi.isAddHaarMeasure _
  let : Measure.IsAddHaarMeasure (vertexHaar (k+1) t) := Measure.pi.isAddHaarMeasure _
  let : Measure.IsAddHaarMeasure (edgeHaar (k+1) t) := Measure.pi.isAddHaarMeasure _
  let R := fun z : EdgeNoise (k+1) t => P (maskOn (insert i S) z)
  let D := fun (u : Vertex k → Torus t) z => R (refresh i u + z)
  have hD : Continuous (Function.uncurry D) :=
    (hP.comp (maskOn_cont _)).comp (((refresh_cont i).comp continuous_fst).add continuous_snd)
  have hI : Integrable (Function.uncurry D) ((vertexHaar k t).prod (edgeHaar (k+1) t)) :=
    hD.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₁ (u) : (∫ z, D u z ∂edgeHaar (k+1) t) = ∫ z, R z ∂edgeHaar (k+1) t :=
    integral_add_left_eq_self R (refresh i u)
  have h₂ (z) : (∫ u, D u z ∂vertexHaar k t) =
      ∫ u, P (along i (maskOn S z) u) ∂vertexHaar k t := by
    simp only [D,R,updated hi]
    exact integral_add_left_eq_self (fun u => P (along i (maskOn S z) u)) (side₀ i (z i))
  have he := integral_integral_swap hI
  simp only [h₁,h₂,integral_const,probReal_univ,one_smul] at he
  exact he

#print axioms integrate_refresh
end Cyclic.Orders.Nil.Central
end
