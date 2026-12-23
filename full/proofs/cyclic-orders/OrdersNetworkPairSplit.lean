import OrdersNetworkPairCube

/-! Exact disintegration of opposite faces into a Haar cube of pairs
and an independent horizontal displacement. This holds at every
dimension for the same paired model. -/

noncomputable section
namespace Cyclic.Orders.Nil.Pair
open Finset MeasureTheory
open scoped Classical
set_option autoImplicit false
variable {d k a : ℕ} (G : Model d)
open Model
open Sampling (cubeModel encode decode)

def raiseFace (k : ℕ) (u : Hor G → ℝ) : Vertex (k+1) → Vec d :=
  glue (fun _ => 0) (fun _ => horLift G u)

def raiseCoeff (k : ℕ) (u : Hor G → ℝ) := encode G (k+1) (raiseFace G k u)

lemma raise_cube (k : ℕ) (u : Hor G → ℝ) : G.Cube (raiseFace G k u) := by
  apply (G.cube_faces_iff 0 _).mpr
  simp only [raiseFace,Function.comp_def,glue_lower,glue_upper]
  exact ⟨Cube.const G _,fun _ => Coord.BoolPoly.const _⟩

lemma raise_decode (k : ℕ) (u : Hor G → ℝ) :
    decode G (k+1) (raiseCoeff G k u) = raiseFace G k u :=
  Sampling.decode_encode _ _ (raise_cube G k u)

theorem cube_kernel (k : ℕ) :
    TorusKernel (displacement G k) (raiseCoeff G k) (embedding G k) where
  hom := displacement_mul G k
  sect u := by
    rw [displacement,raise_decode,raiseFace,glue_upper,glue_lower,horizontal_lift]
    exact sub_zero _
  meas := by
    apply (encode_continuous _ _).measurable.comp (f := raiseFace G k)
    apply measurable_pi_lambda
    intro w
    obtain ⟨v,rfl|rfl⟩ := face_cases 0 w
    · simp only [raiseFace,glue_lower];exact measurable_const
    simp only [raiseFace,glue_upper]
    exact (horLift_continuous _).measurable
  lattice u hu := by
    apply Sampling.encode_integral
    intro w
    obtain ⟨v,rfl|rfl⟩ := face_cases 0 w
    · rw [raiseFace,glue_lower];exact integral_zero
    rw [raiseFace,glue_upper]
    exact horLift_integral G u hu
  ker := displacement_ker G k
  cont := embedding_continuous G k
  inj := embedding_inj G k

def mix (u : A G) (z : Vertex k → (H G).Space) : Vertex (k+1) → G.Space :=
  glue (fun w => fst G (z w)) (fun w => G.leftAction (shift G u) (snd G (z w)))

@[simp] lemma mix_lower (u : A G) (z : Vertex k → (H G).Space) (w : Vertex k) :
    mix G u z (lower 0 w) = fst G (z w) := glue_lower _ _ _

@[simp] lemma mix_upper (u : A G) (z : Vertex k → (H G).Space) (w : Vertex k) :
    mix G u z (upper 0 w) = G.leftAction (shift G u) (snd G (z w)) := glue_upper _ _ _

lemma mix_meas (k : ℕ) : Measurable (Function.uncurry (mix G (k := k))) := by
  apply measurable_pi_lambda
  intro w
  obtain ⟨v,rfl|rfl⟩ := face_cases 0 w
  · simp only [Function.uncurry,mix_lower]
    exact (fst_continuous G).measurable.comp ((measurable_pi_apply v).comp measurable_snd)
  simp only [Function.uncurry,mix_upper]
  exact G.action_measurable.comp (((shift_measurable G).comp measurable_fst).prodMk
    ((snd_continuous G).measurable.comp ((measurable_pi_apply v).comp measurable_snd)))

lemma mix_chart (k : ℕ) (u : A G) (x : (Child G k).Space) :
    mix G u ((H G).cubeMap k x) =
      G.cubeMap (k+1) ((Parent G k).leftAction (TorusKernel.shift (raiseCoeff G k) u)
        ((embedding G k).onSpace x)) := by
  obtain ⟨v,rfl⟩ := (Child G k).project_surjective x
  change mix G u ((H G).cubeMap k ((cubeModel (H G) k).project v)) =
    G.cubeMap (k+1) ((cubeModel G (k+1)).leftAction _
      ((embedding G k).onSpace ((Child G k).project v)))
  rw [cubeMap_action,Hom.onSpace_project,cubeMap_project]
  change mix G u ((H G).cubeChart k v) = fun w => G.leftAction
    (decode G (k+1) (raiseCoeff G k (circleRep u)) w)
    (G.project (decode G (k+1) (insertPair G k v) w))
  rw [raise_decode,insert_decode]
  funext w
  obtain ⟨v,rfl|rfl⟩ := face_cases 0 w
  · rw [mix_lower,flat_lower,raiseFace,glue_lower,action_zero]
    rfl
  rw [mix_upper,flat_upper,raiseFace,glue_upper]
  rfl

theorem split_cubes (k : ℕ) :
    MeasurePreserving (Function.uncurry (mix G (k := k)))
      ((law G).prod ((H G).haarCubes k)) (G.haarCubes (k+1)) := by
  have ha := (MeasurePreserving.id (law G)).prod ((H G).cubeMap_preserving k)
  have hb := (G.cubeMap_preserving (k+1)).comp (cube_kernel G k).split
  refine ⟨mix_meas G k,?_⟩
  rw [← ha.map_eq,Measure.map_map (mix_meas G k) ha.measurable]
  exact (congrArg (fun f => Measure.map f ((law G).prod (Child G k).haar))
    (funext fun z => mix_chart G k z.1 z.2)).trans hb.map_eq

#print axioms cube_kernel
#print axioms split_cubes
end Cyclic.Orders.Nil.Pair
end
