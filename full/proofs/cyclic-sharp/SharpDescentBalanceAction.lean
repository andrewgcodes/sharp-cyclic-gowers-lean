import SharpDescentBalanceHaar
import SharpCoordModeRegular
import SharpShortCharacters

/-! Translation by the highest weight is an action of the compact
coordinate torus. The formula descends through the period lattice
before continuity is asserted, avoiding any continuity assumption
on a choice of representatives. -/
noncomputable section
namespace Cyclic.Sharp.Balance
open Coord MeasureTheory Vertical UnitAddTorus
open scoped Classical
set_option autoImplicit false

variable {d k : ℕ} {G : Model d}

def action (G : Model d) (k : ℕ) (t : Torus (count G k)) (x : G.Space) : G.Space :=
  G.leftAction (lift G k (Ext.rep t)) x

lemma lift_integer (G : Model d) (k : ℕ) (v : Z (count G k)) :
    integral (lift G k (realZ v)) := by
  intro i
  rw [lift_apply]
  split
  · exact ⟨_,rfl⟩
  · exact ⟨0,by simp⟩

lemma action_zero (G : Model d) (k : ℕ) (x : G.Space) : action G k 0 x = x := by
  obtain ⟨a,rfl⟩ := G.project_surjective x
  rw [action,Ext.rep_zero,map_zero,Model.leftAction_project,Model.zero_mul]

lemma action_real (hd : degree G k) (b : Vec (count G k)) (x : G.Space) :
    action G k (Ext.torus b) x = G.leftAction (lift G k b) x := by
  obtain ⟨a,rfl⟩ := G.project_surjective x
  have he : Ext.rep (Ext.torus b) + realZ (Ext.floorTuple b) = b := by
    funext i
    rw [Pi.add_apply,Ext.rep_torus,realZ,sub_add_cancel]
  rw [action,Model.leftAction_project,Model.leftAction_project]
  apply G.project_eq.mpr
  have h := G.equiv_mul (lift_integer G k (Ext.floorTuple b))
    (G.mul (lift G k (Ext.rep (Ext.torus b))) a)
  rw [top_right hd,top_left hd,add_right_comm,← map_add,he] at h
  rw [top_left hd,top_left hd]
  exact h

lemma action_continuous (hd : degree G k) :
    Continuous (fun p : Torus (count G k) × G.Space => action G k p.1 p.2) := by
  have ho : IsOpenMap (id : G.Space → G.Space) := fun _ h => by simpa using h
  have hm := ((torus_open (count G k)).prodMap ho).isQuotientMap
    ((torus_cont _).prodMap continuous_id) ((torus_onto _).prodMap Function.surjective_id)
  apply hm.continuous_iff.mpr
  simp only [Function.comp_def,Prod.map_fst,Prod.map_snd,id_eq,action_real hd]
  have hl : Continuous (fun p : Vec (count G k) × G.Space => G.ofVec (lift G k p.1)) :=
    (lift G k).continuous_of_finiteDimensional.comp continuous_fst
  exact hl.smul continuous_snd

lemma action_left (hd : degree G k) (t : Torus (count G k)) (b : Vec (count G k)) (x : G.Space) :
    action G k t (G.leftAction (lift G k b) x) = action G k (t + Ext.torus b) x := by
  obtain ⟨a,rfl⟩ := G.project_surjective x
  have h : action G k (t + Ext.torus b) (G.project a) =
      G.leftAction (lift G k (Ext.rep t+b)) (G.project a) := by
    simpa only [Ext.torus_add,Ext.torus_rep] using action_real hd (Ext.rep t+b) (G.project a)
  rw [h,action,Model.leftAction_project,Model.leftAction_project,Model.leftAction_project,
    top_left hd,top_left hd,top_left hd,map_add,add_assoc]

def orbitRead (hd : degree G k) (F : Regular.Readout G) :
    C(Torus (count G k),Regular.Readout G) :=
  ContinuousMap.curry
    (⟨fun p => F (action G k p.1 p.2),F.continuous.comp (action_continuous hd)⟩ :
      C(Torus (count G k) × G.Space,ℂ))

@[simp] lemma orbitRead_zero (hd : degree G k) (F : Regular.Readout G) :
    orbitRead hd F 0 = F := by
  apply ContinuousMap.ext
  intro x
  exact congrArg F (action_zero _ _ x)

lemma Pure.haar_zero {F : Regular.Readout G} {l : Z (count G k)} (h : Pure G k l F)
    (hl : l ≠ 0) : (∫ y, F y ∂G.haar) = 0 := by
  obtain ⟨N,hN⟩ := detect hl
  obtain ⟨x,hx⟩ := hN (N+1) (by omega)
  let b := Ext.rep (embed (N+1) (count G k) x)
  have he : mFourier l (Ext.torus b) ≠ 1 := by rw [show Ext.torus b = _ from Ext.torus_rep _]; exact hx
  have hp := G.haar_invariant (lift G k b)
  have hm := integral_map (μ := G.haar) hp.measurable.aemeasurable F.continuous.aestronglyMeasurable
  rw [hp.map_eq] at hm
  simp only [h b,integral_const_mul] at hm
  exact (mul_eq_zero.mp (show (mFourier l (Ext.torus b) - 1) * (∫ y, F y ∂G.haar) = 0 by
    rw [sub_mul,one_mul,← hm,sub_self])).resolve_left (sub_ne_zero.mpr he)

theorem pure_accurate (hd : degree G k) (hlo : DegreeDistributed (k-1))
    (hp : PureSmall G k) {l : Z (count G k)} {F : Regular.Readout G} (h : Pure G k l F) :
    Accurate F := by
  by_cases hl : l = 0
  · subst l; exact Trunc.zero_mode hd hlo h
  intro ε hε
  obtain ⟨T,P,hh⟩ := hp hl F h ε hε
  refine ⟨T,P,?_⟩
  intro p _ hq hP g hg
  rw [h.haar_zero hl,sub_zero]
  exact hh p hq hP g hg

#print axioms action_continuous
#print axioms pure_accurate

end Cyclic.Sharp.Balance
