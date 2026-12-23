import SharpCoordConditionalMass
import SharpNetworkMode

/-! From the passive section of a split extension cube to the twisted
four-cube integral. The equality holds at each fixed active parameter. -/
noncomputable section
namespace Cyclic.Sharp.Vertical.Mode
open MeasureTheory Coord Finset
open scoped Matrix BigOperators
set_option autoImplicit false

variable {d : ℕ}

def bundle (k : ℕ) : ((Fin 4 → Torus k) × Torus k) ≃ᵐ Star.Param (Torus k) where
  toFun x := (x.2,x.1 0,x.1 1,x.1 2,x.1 3)
  invFun z := (Reflect.dirs z,z.1)
  left_inv x := Prod.ext (by funext i; fin_cases i <;> rfl) rfl
  right_inv _ := rfl
  measurable_toFun := by
    change Measurable (fun x : (Fin 4 → Torus k) × Torus k => (x.2,x.1 0,x.1 1,x.1 2,x.1 3))
    fun_prop
  measurable_invFun := (measurable_pi_lambda _ Reflect.measurable_dir).prodMk measurable_fst

lemma bundle_dirs (k : ℕ) (z : (Fin 4 → Torus k) × Torus k) :
    Reflect.dirs (bundle k z) = z.1 := by funext i; fin_cases i <;> rfl

lemma bundle_base (k : ℕ) (z : (Fin 4 → Torus k) × Torus k) : (bundle k z).1 = z.2 := rfl

lemma bundle_preserving (k : ℕ) :
    MeasurePreserving (bundle k) ((steps 4 k).prod (haar k)) (Star.law (haar k)) := by
  let h := haar k
  have h1 : MeasurePreserving (fun a : Fin 1 → Torus k => a 0) (steps 1 k) h :=
    measurePreserving_piUnique (fun _ : Fin 1 => h)
  have h2 : MeasurePreserving (fun a : Fin 2 → Torus k => (a 0,a 1))
      (steps 2 k) (h.prod h) :=
    ((MeasurePreserving.id h).prod h1).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin 2 => h) 0)
  have h3 : MeasurePreserving (fun a : Fin 3 → Torus k => (a 0,a 1,a 2))
      (steps 3 k) (h.prod (h.prod h)) :=
    ((MeasurePreserving.id h).prod h2).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => h) 0)
  have h4 : MeasurePreserving (fun a : Fin 4 → Torus k => (a 0,a 1,a 2,a 3))
      (steps 4 k) (h.prod (h.prod (h.prod h))) :=
    ((MeasurePreserving.id h).prod h3).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin 4 => h) 0)
  exact ((MeasurePreserving.id h).prod h4).comp Measure.measurePreserving_swap

lemma passive_mean {k : ℕ} (F : Twist.Family4 k) (hm : ∀ w, Measurable (F w))
    (hb : ∀ w, ∃ C, ∀ x, ‖F w x‖ ≤ C) :
    (∫ t, (∏ w, Gowers.twist w.card (F w (passiveAt t w))) ∂Star.law (haar k)) =
      Twist.mean4 F := by
  have hi : Integrable (fun p : (Fin 4 → Torus k) × Torus k =>
      Gowers.cube F (fun i => Ext.rep (p.1 i)) (Ext.rep p.2)) ((steps 4 k).prod (haar k)) :=
    Twist.Reflection.part_integrable hm hb univ measurable_fst measurable_snd
  rw [← (bundle_preserving k).integral_comp']
  simp only [passiveAt,bundle_dirs,bundle_base]
  exact integral_prod _ hi

variable (G : Model d) (χ : Z (count G 3)) (U : Split (M G χ))

lemma splitRep_zip (z : Star.Param (Ext U.active)) (t : Star.Param (Passive G χ)) (i : Fin 4) :
    splitRep G χ U (Reflect.dirs (Star.zip U.extEquiv.symm (z,t)) i) =
      (U.realEquiv.symm (Ext.rep (Reflect.dirs z i).base,Ext.rep (Reflect.dirs t i)),
        (Reflect.dirs z i).label) := by
  have he : Reflect.dirs (Star.zip U.extEquiv.symm (z,t)) i =
      U.extEquiv.symm (Reflect.dirs z i,Reflect.dirs t i) := by fin_cases i <;> rfl
  rw [he,splitRep,U.extEquiv.apply_symm_apply]

lemma splitRep_vertex (z : Star.Param (Ext U.active)) (t : Star.Param (Passive G χ)) (w : Vtx) :
    let q := Star.zip U.extEquiv.symm (z,t)
    Gowers.vertex (fun i => splitRep G χ U (Reflect.dirs q i)) (splitRep G χ U q.1) w =
      (U.realEquiv.symm (activeAt z w,passiveAt t w),labelAt z w) := by
  have he : splitRep G χ U (Star.zip U.extEquiv.symm (z,t)).1 =
      (U.realEquiv.symm (Ext.rep z.1.base,Ext.rep t.1),z.1.label) := by
    change splitRep G χ U (U.extEquiv.symm (z.1,t.1)) = _
    rw [splitRep,U.extEquiv.apply_symm_apply]
  dsimp only
  simp only [Gowers.vertex,he,splitRep_zip,activeAt,passiveAt,labelAt]
  apply Prod.ext
  · simp only [Prod.fst_add,Prod.fst_sum,← map_sum,← map_add]
    apply congrArg U.realEquiv.symm
    exact Prod.ext (by simp only [Prod.fst_add,Prod.fst_sum]) (by simp only [Prod.snd_add,Prod.snd_sum])
  · simp only [Prod.snd_add,Prod.snd_sum]

theorem coverCube_passive (f : G.Space → ℂ) (z : Star.Param (Ext U.active))
    (t : Star.Param (Passive G χ)) :
    coverCube G f χ (Star.zip U.extEquiv.symm (z,t)) =
      ∏ w, Gowers.twist w.card (family G f χ U z w (passiveAt t w)) := by
  have hc := cube_cancel G f χ U (activeAt z) (labelAt z) (passiveAt t)
    (vertex_affine _ _) (vertex_affine _ _) (vertex_affine _ _)
  rw [coverCube_split G χ U f]
  refine Eq.trans ?_ hc.symm
  unfold Gowers.cube
  apply prod_congr rfl
  intro w _
  rw [splitRep_vertex G χ U]
  rfl

variable {f : G.Space → ℂ}

theorem I_eq_mean4 (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ 1) (z : Star.Param (Ext U.active)) :
    I G f χ U z = Twist.mean4 (family G f χ U z) := by
  have h := joint G χ U hf hb (activeAt z) (labelAt z) (vertex_affine _ _)
  rw [I_eq]
  simp_rw [coverCube_passive]
  exact passive_mean _ (fun w => (h.conditions w).measurable) (fun w => (h.conditions w).bounded)

#print axioms bundle_preserving
#print axioms coverCube_passive
#print axioms I_eq_mean4
end Cyclic.Sharp.Vertical.Mode
