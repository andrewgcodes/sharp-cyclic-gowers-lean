import CoordFibreGroup

/-! Unit commutators in the sparse extension. -/
noncomputable section
namespace Cyclic.Coord.Fibre
open Resolution
set_option autoImplicit false
variable {d : ℕ}

def unitVec (i : Fin d) := axis i 1

lemma integral_unit (i : Fin d) : integral (unitVec i) := by simpa [unitVec] using axis_int i 1

lemma unit_bound (i j : Fin d) : |unitVec i j| ≤ 1 :=
  (abs_coord_le _ _).trans (by simp [unitVec,norm_axis])

lemma comm_swap (G : Model d) (x y : Vec d) : G.comm y x = -G.comm x y := by
  have hc {z w : Vec d} : G.level 2 (G.comm z w) :=
    G.level_comm (G.level_one z) (G.level_one w)
  have he : G.comm y x = G.inv (G.comm x y) := by
    rw [Model.comm,Model.comm,G.inv_prod (G.mul x y) (G.inv (G.mul y x)),G.inv_inv]
  have hh : G.mul (G.comm y x) (G.comm x y) = 0 := by rw [he,G.inv_mul]
  ext u
  have e := G.mul_low (@hc y x) (@hc x y) u (Nat.lt_succ_of_le (G.degree u))
  rw [hh] at e
  exact eq_neg_of_add_eq_zero_left e.symm

lemma comm_of_swap (G : Model d) (x y z : Vec d) (h : G.mul x y = G.mul z (G.mul y x)) :
    G.comm x y = z := by rw [Model.comm,h,G.mul_inv_cancel_right]

namespace Base
variable (Y : Base d)

lemma k_unit_self (i : Fin d) : Y.K (unitVec i) (unitVec i) = 0 := by
  apply sub_eq_zero.mpr
  apply Y.G.ordered
  exact fun _ _ h k => le_of_eq ((axis_support h).trans (axis_support k).symm)

lemma k_unit (h : Y.G.PresentationHeight 1) (i j l : Fin d) :
    |Y.K (unitVec i) (unitVec j) l| ≤ 1 := by
  have hu : |Y.G.comm (unitVec i) (unitVec j) l| ≤ 1 := by simpa [unitVec] using h i j l
  rcases le_total i j with e|e
  · have he : Y.G.mul (unitVec i) (unitVec j) = unitVec i + unitVec j :=
      Y.G.ordered _ _ (fun _ _ hi hj => by rw [axis_support hi,axis_support hj]; exact e)
    simp [K,Control.err,he]
  have he : Y.G.mul (unitVec j) (unitVec i) = unitVec j + unitVec i :=
    Y.G.ordered _ _ (fun _ _ hj hi => by rw [axis_support hj,axis_support hi]; exact e)
  have eq : Y.G.comm (unitVec i) (unitVec j) = Y.K (unitVec i) (unitVec j) := by
    apply comm_of_swap
    rw [Y.mul_eq (Y.K _ _),Y.k_high (Control.err_high _ _ _),add_zero,he]
    unfold K Control.err
    abel
  rwa [eq] at hu

def base (t : ℝ) (g : Vec d) : Elt d := ⟨t,g,0,0,0,0,0⟩
def poly (A D B : Vec d) (b c : ℝ) : Elt d := ⟨0,0,A,D,B,b,c⟩

lemma base_op (t s : ℝ) (g h : Vec d) :
    Y.op (base t g) (base s h) = base (t+s) (Y.G.mul g h) := by
  simp [op,base]

def delta (u v : Elt d) := Y.read (Y.H.comm (Y.pack u) (Y.pack v))

lemma delta_of (u v l : Elt d) (h : Y.op u v = Y.op l (Y.op v u)) : Y.delta u v = l := by
  have hh : Y.H.mul (Y.pack u) (Y.pack v) =
      Y.H.mul (Y.pack l) (Y.H.mul (Y.pack v) (Y.pack u)) := by simp only [pack_mul,h]
  rw [delta,comm_of_swap _ _ _ _ hh,read_pack]

lemma delta_base (t s : ℝ) (g h : Vec d) :
    Y.delta (base t g) (base s h) = base 0 (Y.G.comm g h) := by
  apply Y.delta_of
  rw [Y.base_op,Y.base_op,Y.base_op,zero_add,add_comm t,Model.comm,Y.G.inv_mul_cancel_right]

lemma z_zero : Y.z 0 = 0 := by ext; simp [z,vert]

lemma delta_poly (A D B A' D' B' : Vec d) (b c b' c' : ℝ) :
    Y.delta (poly A D B b c) (poly A' D' B' b' c') = 0 := by
  have he : Y.op (poly A D B b c) (poly A' D' B' b' c') =
      Y.op (poly A' D' B' b' c') (poly A D B b c) := by
    simp [op,poly,x,Y.z_zero,add_comm]
  have h : Y.H.mul (Y.pack (poly A D B b c)) (Y.pack (poly A' D' B' b' c')) =
      Y.H.mul (Y.pack (poly A' D' B' b' c')) (Y.pack (poly A D B b c)) := by simp only [pack_mul,he]
  rw [delta,Model.comm,h,Model.mul_inv,read_zero]

lemma delta_time (A D B : Vec d) (b c : ℝ) :
    Y.delta (base 1 0) (poly A D B b c) = poly 0 0 (-A) 0 (-b) := by
  apply Y.delta_of
  ext <;> simp [op,base,poly,x,Y.z_zero]

lemma delta_generator (i : Fin d) (A D B : Vec d) (b c : ℝ) :
    Y.delta (base 0 (unitVec i)) (poly A D B b c) =
    poly 0 0 (-Y.T (unitVec i) D) (-dot A (Y.x (unitVec i)))
      (-dot B (Y.x (unitVec i)) - dot D (unitVec i)) := by
  apply Y.delta_of
  apply Y.ext_raw
  · simp [op,base,poly]
  · simp [op,base,poly]
  · simp [op,base,poly]
  · simp [op,base,poly]
  · simp [op,base,poly]
  · simp [op,base,poly]
  simp only [Y.op_raw]
  simp only [op,base,poly,raw,add_zero,zero_add,zero_dot,dot_zero,neg_dot,
    Y.G.zero_mul,Y.dot_T,Y.k_x_right,Y.k_unit_self]
  ring

def Good (u v : Elt d) : Prop := ∀ s, |(Y.delta u v).get s| ≤ 1

lemma good_swap {u v : Elt d} (h : Y.Good u v) : Y.Good v u := by
  intro s
  simpa only [delta,read_get,comm_swap Y.H (Y.pack u) (Y.pack v),Pi.neg_apply,abs_neg]
    using h s

lemma good_base (h : Y.G.PresentationHeight 1) (i j : Fin d) :
    Y.Good (base 0 (unitVec i)) (base 0 (unitVec j)) := by
  intro s
  rw [Y.delta_base]
  cases s with
  | base r => simpa [unitVec] using! h i j r
  | _ => simp [Elt.get,base]

def pure (u : Elt d) := u.t = 0 ∧ u.g = 0

lemma good_poly {u v : Elt d} (hu : pure u) (hv : pure v) : Y.Good u v := by
  have eu : u = poly u.A u.D u.B u.b u.c := Elt.ext hu.1 hu.2 rfl rfl rfl rfl rfl
  have ev : v = poly v.A v.D v.B v.b v.c := Elt.ext hv.1 hv.2 rfl rfl rfl rfl rfl
  intro s
  rw [eu,ev,Y.delta_poly]
  cases s <;> change |(0:ℝ)| ≤ 1 <;> simp

def gen (s : Id d) : Elt d :=
  match s with
  | .time => base 1 0
  | .base i => base 0 (unitVec i)
  | .a i => poly (unitVec i) 0 0 0 0
  | .linZ i => poly 0 (unitVec i) 0 0 0
  | .linX i => poly 0 0 (unitVec i) 0 0
  | .linT => poly 0 0 0 1 0
  | .unit => poly 0 0 0 0 1

lemma read_gen (s : Id d) : Y.read (axis (Y.key s) 1) = gen s := by
  cases s <;> ext <;> simp [read,axis,key,gen,base,poly,unitVec]

lemma good_time (s : Id d) : Y.Good (base 1 0) (gen s) := by
  intro t
  have h0 (g : Vec d) : Y.G.comm 0 g = 0 := by simp [Model.comm]
  cases s <;> simp only [gen,delta_base,delta_time,h0] <;> cases t <;>
    simp [Elt.get,base,poly,unit_bound]

lemma dot_x_unit (i j : Fin d) : |dot (unitVec j) (Y.x (unitVec i))| ≤ 1 := by
  rw [show unitVec j = axis j 1 from rfl,axis_dot,mul_one]
  by_cases hj : Y.G.w j = 1 <;> simp [x,hor,hj,unit_bound]

lemma good_generator (h : Y.G.PresentationHeight 1) (i : Fin d) (s : Id d) :
    Y.Good (base 0 (unitVec i)) (gen s) := by
  have ht (j l : Fin d) : |Y.T (unitVec i) (unitVec j) l| ≤ 1 := by
    rw [T,show unitVec j = axis j 1 from rfl,axis_dot,mul_one]
    exact Y.k_unit h i l j
  have hd (j : Fin d) : |dot (unitVec j) (unitVec i)| ≤ 1 := by
    rw [show unitVec j = axis j 1 from rfl,axis_dot,mul_one]
    exact unit_bound _ _
  cases s with
  | time => exact Y.good_swap (Y.good_time (.base i))
  | base j => exact Y.good_base h i j
  | _ =>
    intro t
    simp only [gen,delta_generator]
    cases t <;> simp [Elt.get,poly,ht,hd,Y.dot_x_unit]

theorem height (h : Y.G.PresentationHeight 1) : Y.H.PresentationHeight 1 := by
  have hg (s t : Id d) : Y.Good (gen s) (gen t) := by
    cases s with
    | time => exact Y.good_time t
    | base i => exact Y.good_generator h i t
    | _ =>
      cases t with
      | time => exact Y.good_swap (Y.good_time _)
      | base i => exact Y.good_swap (Y.good_generator h i _)
      | _ => exact Y.good_poly ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  unfold Model.PresentationHeight
  refine Y.all_keys fun s => Y.all_keys fun t => Y.all_keys fun r => ?_
  have he (i : Id d) : Y.pack (gen i) = axis (Y.key i) 1 := by rw [← Y.read_gen,Y.pack_read]
  simpa only [delta,read_get,he,Nat.cast_one] using hg s t r

#print axioms height
end Base
end Cyclic.Coord.Fibre
