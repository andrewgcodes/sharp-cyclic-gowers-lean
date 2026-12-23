import SharpCoordCycleDefs

/-! Center a periodic curve at any parameter by a bounded left
translation and a single integral right translation. -/
noncomputable section
namespace Cyclic.Sharp.Balance
open Coord Vertical
open scoped Classical
set_option autoImplicit false
variable {d p : ℕ} {G : Model d}

def cellRep (G : Model d) (x : Vec d) := (G.fundamental x).choose

def cellLabel (G : Model d) (x : Vec d) := G.mul (G.inv (cellRep G x)) x

lemma cellRep_box (G : Model d) (x : Vec d) : InBox (cellRep G x) :=
  (G.fundamental x).choose_spec.2

lemma cellRep_mem (G : Model d) (x : Vec d) : cellRep G x ∈ Set.Icc (0:Vec d) 1 :=
  ⟨fun i => (cellRep_box G x i).1,fun i => (cellRep_box G x i).2.le⟩

lemma cellLabel_integral (G : Model d) (x : Vec d) : integral (cellLabel G x) :=
  (G.fundamental x).choose_spec.1.symm

lemma cellRep_mul (G : Model d) (x : Vec d) : G.mul (cellRep G x) (cellLabel G x) = x :=
  G.mul_inv_cancel _ _

def center {g : ℤ → Vec d} (hg : G.Curve g)
    (hp : ∀ x y : ℤ, (x : ZMod p) = (y : ZMod p) → G.EquivMod (g x) (g y)) : Cycle G p where
  path n := G.mul (G.mul (G.inv (cellRep G (g 0))) (g n)) (G.inv (cellLabel G (g 0)))
  curve := ((G.curve_const _).mul hg).mul (G.curve_const _)
  zero := G.mul_inv (cellLabel G (g 0))
  periodic := by
    intro x y he
    have hi := G.inv_integral (cellLabel_integral G (g 0))
    exact (G.equiv_mul hi _).symm.trans
      (((hp x y he).mul_left (G.inv (cellRep G (g 0)))).trans (G.equiv_mul hi _))

lemma center_recover {g : ℤ → Vec d} (hg : G.Curve g)
    (hp : ∀ x y : ℤ, (x : ZMod p) = (y : ZMod p) → G.EquivMod (g x) (g y)) (n : ℤ) :
    G.mul (G.mul (cellRep G (g 0)) ((center hg hp).path n)) (cellLabel G (g 0)) = g n := by
  simp only [center,← G.assoc,G.mul_inv]
  simp

lemma center_project {g : ℤ → Vec d} (hg : G.Curve g)
    (hp : ∀ x y : ℤ, (x : ZMod p) = (y : ZMod p) → G.EquivMod (g x) (g y)) (n : ℤ) :
    G.project (G.mul (cellRep G (g 0)) ((center hg hp).path n)) = G.project (g n) :=
  G.project_eq.mpr (Model.equiv_iff.mpr ⟨_,cellLabel_integral G _,center_recover hg hp n⟩)

namespace Cycle
variable (g : Cycle G p)

def x (h : ℤ) := cellRep G (g.path h)
def gamma (h : ℤ) := cellLabel G (g.path h)

lemma x_box (h : ℤ) : InBox (g.x h) := cellRep_box _ _
lemma x_mem (h : ℤ) : g.x h ∈ Set.Icc (0:Vec d) 1 := cellRep_mem _ _
lemma gamma_integral (h : ℤ) : integral (g.gamma h) := cellLabel_integral _ _
lemma x_mul_gamma (h : ℤ) : G.mul (g.x h) (g.gamma h) = g.path h := cellRep_mul _ _

lemma shift_periodic (h : ℤ) (n m : ℤ) (he : (n:ZMod p) = (m:ZMod p)) :
    G.EquivMod (g.path (n+h)) (g.path (m+h)) :=
  g.periodic _ _ (by rw [Int.cast_add,Int.cast_add,he])

def shift (h : ℤ) : Cycle G p := center (curve_shift g.curve h) (g.shift_periodic h)

lemma shift_path (h n : ℤ) : (g.shift h).path n =
    G.mul (G.mul (G.inv (g.x h)) (g.path (n+h))) (G.inv (g.gamma h)) := by
  simp only [shift,center,zero_add,x,gamma]

lemma shift_recover (h n : ℤ) :
    G.mul (G.mul (g.x h) ((g.shift h).path n)) (g.gamma h) = g.path (n+h) := by
  simpa only [zero_add] using! center_recover (curve_shift g.curve h) (g.shift_periodic h) n

theorem shift_project (h n : ℤ) :
    G.project (G.mul (g.x h) ((g.shift h).path n)) = G.project (g.path (n+h)) :=
  G.project_eq.mpr (Model.equiv_iff.mpr ⟨_,g.gamma_integral h,g.shift_recover h n⟩)

#print axioms shift_recover
#print axioms shift_project
end Cycle
end Cyclic.Sharp.Balance
