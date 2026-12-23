import CoordFibreBase

/-!
# A sparse polynomial extension
Use a right action and the functions
A·u v + D·z + B·u + b v + c on formal variables (v,u,z).
The action of (t,g) sends (v,u,z) to (v+t,u+x(g),z+g+K(g,u)).
Putting the weight-two base generators after the D generators adds
D·z(g) to the raw constant. This is the only change of coordinates.
-/
noncomputable section
namespace Cyclic.Coord.Fibre
open Resolution
set_option autoImplicit false
variable {d : ℕ}

@[ext] structure Elt (d : ℕ) where
  t : ℝ
  g : Vec d
  A : Vec d
  D : Vec d
  B : Vec d
  b : ℝ
  c : ℝ

instance : Zero (Elt d) := ⟨⟨0,0,0,0,0,0,0⟩⟩

namespace Base
variable (Y : Base d) (u v w : Elt d)

def raw : ℝ := u.c + dot u.D (Y.z u.g)

def op : Elt d where
  t := u.t + v.t
  g := Y.G.mul u.g v.g
  A := u.A + v.A
  D := u.D + v.D
  B := u.B + v.B + v.t • u.A + Y.T v.g u.D
  b := u.b + v.b + dot u.A (Y.x v.g)
  c := u.c + v.c + u.b*v.t + dot u.B (Y.x v.g) + dot u.D (Y.x v.g) +
    v.t * dot u.A (Y.x v.g) - dot v.D (Y.z u.g) - dot (u.D+v.D) (Y.K u.g v.g)

lemma op_raw : Y.raw (Y.op u v) = Y.raw u + Y.raw v + u.b * v.t +
    dot u.B (Y.x v.g) + dot u.D v.g + v.t * dot u.A (Y.x v.g) := by
  have h : dot u.D v.g = dot u.D (Y.x v.g) + dot u.D (Y.z v.g) := by
    rw [← dot_add,Y.split]
  simp only [raw,op,Y.z_mul,add_dot,dot_add,h]
  ring

lemma ext_raw (ht : u.t = v.t) (hg : u.g = v.g) (ha : u.A = v.A) (hd : u.D = v.D)
    (hB : u.B = v.B) (hb : u.b = v.b) (hc : Y.raw u = Y.raw v) : u = v := by
  simp only [raw,hg,hd,add_left_inj] at hc
  exact Elt.ext ht hg ha hd hB hb hc

lemma assoc : Y.op (Y.op u v) w = Y.op u (Y.op v w) := by
  apply Y.ext_raw
  · exact add_assoc _ _ _
  · exact Y.G.assoc _ _ _
  · exact add_assoc _ _ _
  · exact add_assoc _ _ _
  · simp only [op,Y.T_mul,Y.T_add,add_smul,smul_add]; abel
  · simp only [op,Y.x_mul,dot_add,add_dot]; ring
  simp only [Y.op_raw]
  simp only [op,Y.x_mul,add_dot,dot_add,smul_dot,Y.dot_T,Y.k_x_right]
  rw [Y.mul_eq v.g w.g,dot_add,dot_add]
  ring

def lift (D : Vec d) (t : ℝ) (g : Vec d) : Elt d where
  t := t
  g := g
  A := Y.T g D
  D := t • D
  B := t • Y.T g D
  b := dot D g
  c := t * dot D (Y.x g)

lemma lift_raw (D : Vec d) (t : ℝ) (g : Vec d) : Y.raw (Y.lift D t g) = t * dot D g := by
  simp only [raw,lift,smul_dot,← mul_add,← dot_add,Y.split]

lemma lift_mul (D : Vec d) (t s : ℝ) (g h : Vec d) :
    Y.op (Y.lift D t g) (Y.lift D s h) = Y.lift D (t+s) (Y.G.mul g h) := by
  apply Y.ext_raw
  · rfl
  · rfl
  · exact (Y.T_mul _ _ _).symm
  · exact (add_smul t s D).symm
  · simp only [op,lift,Y.T_smul,Y.T_mul,add_smul,smul_add]; abel
  · simp only [op,lift,Y.dot_T,Y.k_x_right]
    rw [Y.mul_eq,dot_add,dot_add]
  rw [Y.op_raw,Y.lift_raw,Y.lift_raw,Y.lift_raw]
  simp only [lift,smul_dot,Y.dot_T,Y.k_x_right]
  rw [Y.mul_eq,dot_add,dot_add]
  ring

def Integer (u : Elt d) : Prop :=
  IsZ u.t ∧ integral u.g ∧ integral u.A ∧ integral u.D ∧ integral u.B ∧ IsZ u.b ∧ IsZ u.c

lemma raw_int (hu : Integer u) : IsZ (Y.raw u) := hu.2.2.2.2.2.2.add
  (dot_int hu.2.2.2.1 (Y.z_integral hu.2.1))

lemma op_int (hu : Integer u) (hv : Integer v) : Integer (Y.op u v) := by
  obtain ⟨ht,hg,ha,hd,hB,hb,hc⟩ := hu
  obtain ⟨it,ig,ia,id,iB,ib,ic⟩ := hv
  have hx := Y.x_integral ig
  have hz := Y.z_integral hg
  have hk := Y.k_integral hg ig
  have hT := Y.T_integral ig hd
  have hD : integral (u.D+v.D) := fun i => IsZ.add (hd i) (id i)
  exact ⟨ht.add it,Y.G.mul_integral hg ig,fun i => IsZ.add (ha i) (ia i),hD,
    fun i => ((IsZ.add (hB i) (iB i)).add (it.mul (ha i))).add (hT i),
    (hb.add ib).add (dot_int ha hx),
    ((((((hc.add ic).add (hb.mul it)).add (dot_int hB hx)).add (dot_int hd hx)).add
      (it.mul (dot_int ha hx))).sub (dot_int id hz)).sub (dot_int hD hk)⟩

lemma lift_int {D : Vec d} {t : ℝ} {g : Vec d} (hD : integral D) (ht : IsZ t)
    (hg : integral g) : Integer (Y.lift D t g) :=
  ⟨ht,hg,Y.T_integral hg hD,fun i => ht.mul (hD i),
    fun i => ht.mul (Y.T_integral hg hD i),dot_int hD hg,ht.mul (dot_int hD (Y.x_integral hg))⟩

#print axioms assoc
#print axioms lift_mul
#print axioms lift_int
end Base
end Cyclic.Coord.Fibre
