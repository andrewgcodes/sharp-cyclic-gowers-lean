import CoordResolution

/-!
# The bilinear term of a degree-two presentation
The linear map T(g,D) is the transpose action of the bilinear correction.
All coordinate formulas below are valid also with empty layers.
-/
noncomputable section
namespace Cyclic.Coord.Fibre
open Resolution Finset
set_option autoImplicit false
variable {d : ℕ}

structure Base (d : ℕ) where
  G : Model d
  low : ∀ i, G.w i ≤ 2

namespace Base
variable (Y : Base d)

abbrev x (g : Vec d) := hor Y.G g
abbrev z (g : Vec d) := vert Y.G g
abbrev K (g h : Vec d) := Control.err Y.G g h

lemma split (g : Vec d) : Y.x g + Y.z g = g := by
  ext i
  by_cases e : Y.G.w i = 1 <;> simp [x,z,hor,vert,e]

lemma mul_eq (g h : Vec d) : Y.G.mul g h = g + h + Y.K g h := by
  unfold K Control.err
  abel

lemma k_x (g h : Vec d) : Y.x (Y.K g h) = 0 := by
  ext i
  by_cases e : Y.G.w i = 1
  · simp only [x,hor,if_pos e]
    exact Control.err_high Y.G g h i (by omega)
  simp [x,hor,e]

lemma x_mul (g h : Vec d) : Y.x (Y.G.mul g h) = Y.x g + Y.x h := hor_mul Y.G g h

lemma z_mul (g h : Vec d) : Y.z (Y.G.mul g h) = Y.z g + Y.z h + Y.K g h := by
  apply add_left_cancel (a := Y.x (Y.G.mul g h))
  rw [Y.split,Y.x_mul,Y.mul_eq]
  conv => lhs; lhs; rw [← Y.split g,← Y.split h]
  abel

lemma k_bi (r : Fin d) : Control.Bi (fun g h => Y.K g h r) := by
  apply Control.cross_two Y.G (Control.err_law Y.G r) (Y.low r) Control.Bi
  · constructor <;> intro _ x u a <;> simp
  · intro i j
    constructor <;> intro _ x u a <;> simp [mul_add,add_mul,mul_assoc,mul_left_comm]
  · exact fun h a => h.scale a
  · exact fun h k => h.add k

@[simp] lemma k_zero (g : Vec d) : Y.K g 0 = 0 := by simp [K,Control.err]
@[simp] lemma zero_k (g : Vec d) : Y.K 0 g = 0 := by simp [K,Control.err]

lemma k_add (g h j : Vec d) : Y.K (g+h) j = Y.K g j + Y.K h j := by
  ext r
  exact ((Y.k_bi r).fst j).linear.map_add g h

lemma k_smul (g h : Vec d) (a : ℝ) : Y.K (a • g) h = a • Y.K g h := by
  ext r
  exact ((Y.k_bi r).fst h).linear.map_smul a g

lemma k_add' (g h j : Vec d) : Y.K g (h+j) = Y.K g h + Y.K g j := by
  ext r
  exact ((Y.k_bi r).snd g).linear.map_add h j

lemma k_smul' (g h : Vec d) (a : ℝ) : Y.K g (a • h) = a • Y.K g h := by
  ext r
  exact ((Y.k_bi r).snd g).linear.map_smul a h

lemma k_high {g : Vec d} (hg : Y.G.level 2 g) (h : Vec d) : Y.K g h = 0 := by
  ext i
  exact Y.G.cross_vanish (Y.G.law i) hg (Y.G.level_one h) (Nat.lt_succ_of_le (Y.low i))

lemma k_high' {h : Vec d} (hh : Y.G.level 2 h) (g : Vec d) : Y.K g h = 0 := by
  ext i
  exact Y.G.cross_vanish (Y.G.law i) (Y.G.level_one g) hh (Nat.lt_succ_of_le (Y.low i))

lemma k_x_right (g h : Vec d) : Y.K g (Y.x h) = Y.K g h := by
  conv => rhs; rw [← Y.split h,Y.k_add',Y.k_high' (vert_level _ _),add_zero]

lemma k_mul (g h j : Vec d) : Y.K (Y.G.mul g h) j = Y.K g j + Y.K h j := by
  rw [Y.mul_eq,Y.k_add,Y.k_high (Control.err_high _ _ _),add_zero,Y.k_add]

lemma k_integral {g h} (hg : integral g) (hh : integral h) : integral (Y.K g h) :=
  (Y.G.mul_integral hg hh).sub (fun i => IsZ.add (hg i) (hh i))

lemma x_integral {g} (hg : integral g) : integral (Y.x g) := by
  intro i
  by_cases e : Y.G.w i = 1
  · simpa [x,hor,e] using hg i
  exact ⟨0,by simp [x,hor,e]⟩

lemma z_integral {g} (hg : integral g) : integral (Y.z g) := by
  intro i
  by_cases e : Y.G.w i = 1
  · exact ⟨0,by simp [z,vert,e]⟩
  simpa [z,vert,e] using hg i

def T (g D : Vec d) : Vec d := fun i => dot D (Y.K g (axis i 1))

lemma T_add (g D D' : Vec d) : Y.T g (D+D') = Y.T g D + Y.T g D' := by
  ext; simp [T, add_dot]

lemma T_smul (g D : Vec d) (a : ℝ) : Y.T g (a • D) = a • Y.T g D := by
  ext; simp [T,smul_dot]

lemma T_mul (g h D : Vec d) : Y.T (Y.G.mul g h) D = Y.T g D + Y.T h D := by
  ext; simp [T,Y.k_mul,dot_add]

@[simp] lemma T_zero (g : Vec d) : Y.T g 0 = 0 := by ext; simp [T]
@[simp] lemma zero_T (g : Vec d) : Y.T 0 g = 0 := by ext; simp [T]

lemma dot_T (g D u : Vec d) : dot (Y.T g D) u = dot D (Y.K g u) := by
  have h : IsLinearMap ℝ (fun y => dot D (Y.K g y)) := by
    constructor
    · intro v w; simp [Y.k_add',dot_add]
    · intro r v; simp [Y.k_smul',dot_smul]
  let L := h.mk' _
  have he := congrArg L (Control.basis_expansion u)
  rw [map_sum] at he
  rw [← show ∑ i, L (u i • Control.e i) = dot D (Y.K g u) from he]
  simp only [dot,T,Control.e,map_smul,smul_eq_mul]
  exact sum_congr rfl (fun i _ => mul_comm _ _)

lemma T_integral {g D} (hg : integral g) (hD : integral D) : integral (Y.T g D) :=
  fun i => dot_int hD (Y.k_integral hg (by simpa using axis_int i 1))

lemma T_high {g} (hg : Y.G.level 2 g) (D : Vec d) : Y.T g D = 0 := by
  ext i; simp [T,Y.k_high hg]

lemma T_axis (g D : Vec d) (i : Fin d) :
    Y.T g D i = ∑ j, g j * dot D (Y.K (axis j 1) (axis i 1)) := by
  have h : IsLinearMap ℝ (fun y => dot D (Y.K y (axis i 1))) := by
    constructor
    · intro v w; simp [Y.k_add, dot_add]
    · intro r v; simp [Y.k_smul,dot_smul]
  let L := h.mk' _
  have he := congrArg L (Control.basis_expansion g)
  simp only [map_sum,map_smul,smul_eq_mul,Control.e] at he
  exact he.symm

#print axioms k_bi
#print axioms dot_T
end Base
end Cyclic.Coord.Fibre
