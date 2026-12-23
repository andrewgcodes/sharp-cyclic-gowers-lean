import SharpNetworkModeDefs
import SharpDescentCoverFace

/-! The raw four-cube product is independent of the chosen lifts of
the base and all four directions. A change at one slot is constant
on a three-face, where its phase correction has degree at most two. -/

noncomputable section
namespace Cyclic.Sharp.Vertical.Mode
open MeasureTheory Coord Finset
open scoped Matrix ComplexConjugate Classical BigOperators
set_option autoImplicit false

variable {d : ℕ} (G : Model d) (χ : Z (count G 3)) (U : Split (M G χ))

variable (f : G.Space → ℂ)

lemma raw_face_shift (i : Fin 4) (x : Cover G) (h : Fin 4 → Cover G)
    (n : Z (count G 1)) :
    Gowers.face i (Reflect.same (rawMode G f χ)) h (x + shiftVector G χ n) =
    Gowers.face i (Reflect.same (rawMode G f χ)) h x := by
  have he (w : Vtx) : Gowers.vertex h (x + shiftVector G χ n) w =
      Coord.affine x h w + shiftVector G χ n := by
    unfold Gowers.vertex Coord.affine
    abel
  simp only [Gowers.face,Reflect.same,he,raw_shift,Gowers.twist_mul,prod_mul_distrib]
  rw [face_cancel i (modePhase_degree G χ n x h),one_mul]
  rfl

lemma raw_face_congr (i : Fin 4) (h : Fin 4 → Cover G) {x y : Cover G}
    (he : Ext.lift (M G χ) x = Ext.lift (M G χ) y) :
    Gowers.face i (Reflect.same (rawMode G f χ)) h x =
    Gowers.face i (Reflect.same (rawMode G f χ)) h y := by
  have hu (a : Cover G) :
      Gowers.face i (Reflect.same (rawMode G f χ)) h (Ext.sectionRep (Ext.lift (M G χ) a)) =
      Gowers.face i (Reflect.same (rawMode G f χ)) h a := by
    have e := raw_face_shift G χ f i (Ext.sectionRep (Ext.lift (M G χ) a)) h (Ext.floorTuple a.1)
    rw [restore] at e
    exact e.symm
  rw [← hu x,← hu y,he]

theorem base_congr (h : Fin 4 → Cover G) {x y : Cover G}
    (he : Ext.lift (M G χ) x = Ext.lift (M G χ) y) :
    Gowers.cube (Reflect.same (rawMode G f χ)) h x =
    Gowers.cube (Reflect.same (rawMode G f χ)) h y := by
  let g := Reflect.same (rawMode G f χ)
  have h₁ (v : Cover G) : Gowers.cube g h v =
      Gowers.face 0 g h v * conj (Gowers.face 0 g h (v+h 0)) := by
    have e := Gowers.cube_split g h 0 v (h 0)
    rw [Function.update_eq_self] at e
    exact e
  have he' : Ext.lift (M G χ) (x+h 0) = Ext.lift (M G χ) (y+h 0) := by rw [map_add,map_add,he]
  rw [h₁,h₁,raw_face_congr G χ f _ _ he,raw_face_congr G χ f _ _ he']

theorem direction_congr (x : Cover G) (h : Fin 4 → Cover G) (i : Fin 4) {u v : Cover G}
    (he : Ext.lift (M G χ) u = Ext.lift (M G χ) v) :
    Gowers.cube (Reflect.same (rawMode G f χ)) (Function.update h i u) x =
    Gowers.cube (Reflect.same (rawMode G f χ)) (Function.update h i v) x := by
  have he' : Ext.lift (M G χ) (x+u) = Ext.lift (M G χ) (x+v) := by rw [map_add,map_add,he]
  rw [Gowers.cube_split,Gowers.cube_split]
  exact congrArg (fun a => Gowers.face i (Reflect.same (rawMode G f χ)) h x * conj a)
    (raw_face_congr G χ f i h he')

theorem lifts_congr {x y : Cover G} {h k : Fin 4 → Cover G}
    (hx : Ext.lift (M G χ) x = Ext.lift (M G χ) y)
    (hh : ∀ i, Ext.lift (M G χ) (h i) = Ext.lift (M G χ) (k i)) :
    Gowers.cube (Reflect.same (rawMode G f χ)) h x =
    Gowers.cube (Reflect.same (rawMode G f χ)) k y := by
  let g := Reflect.same (rawMode G f χ)
  let mix := fun (S : Finset (Fin 4)) i => if i ∈ S then k i else h i
  have hp (S : Finset (Fin 4)) : Gowers.cube g (mix S) y = Gowers.cube g h y := by
    induction S using Finset.induction_on with
    | empty => simp [mix]
    | @insert i S hi ih =>
      have e₁ : mix (insert i S) = Function.update (mix S) i (k i) := by
        funext j
        by_cases hj : j = i <;> simp [mix,hj]
      have e₂ : Function.update (mix S) i (h i) = mix S := by
        conv_lhs => arg 3; rw [show h i = mix S i by simp [mix,hi]]
        exact Function.update_eq_self _ _
      rw [e₁,direction_congr G χ f y (mix S) i (hh i).symm,e₂,ih]
  have he := hp univ
  rw [show mix univ = k by funext i; simp [mix]] at he
  exact (base_congr G χ f _ hx).trans he.symm

theorem coverCube_lift (z : Star.Param (Extension G χ)) (x : Cover G) (h : Fin 4 → Cover G)
    (hx : Ext.lift (M G χ) x = z.1) (hh : ∀ i, Ext.lift (M G χ) (h i) = Reflect.dirs z i) :
    coverCube G f χ z = Gowers.cube (Reflect.same (rawMode G f χ)) h x := by
  apply lifts_congr
  · rw [Ext.lift_sectionRep,hx]
  · intro i
    rw [Ext.lift_sectionRep,hh]

def splitRep (x : Extension G χ) : Cover G :=
  (U.realEquiv.symm (Ext.rep (U.extEquiv x).1.base,Ext.rep (U.extEquiv x).2),
    (U.extEquiv x).1.label)

lemma splitRep_lift (x : Extension G χ) : Ext.lift (M G χ) (splitRep G χ U x) = x := by
  have he := U.ext_rep_symm (U.extEquiv x).1 (U.extEquiv x).2
  rw [Prod.mk.eta,U.extEquiv.symm_apply_apply] at he
  exact he.symm

theorem coverCube_split (z : Star.Param (Extension G χ)) :
    coverCube G f χ z = Gowers.cube (Reflect.same (rawMode G f χ))
      (fun i => splitRep G χ U (Reflect.dirs z i)) (splitRep G χ U z.1) :=
  coverCube_lift G χ f z _ _ (splitRep_lift _ _ _ _) (fun _ => splitRep_lift _ _ _ _)

#print axioms lifts_congr
#print axioms coverCube_lift
#print axioms coverCube_split

end Cyclic.Sharp.Vertical.Mode
end
