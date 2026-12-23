import SharpDenomSparseEmbed
import CoordResolutionQuad

/-!
# Shift coordinates over a sparse two-step group
The final centre is distinguished by τ. Its symmetric matrix gives the
second differences of the quadratic block in the binomial basis. Every
other centre is affine; the horizontal entries are constants.
-/
noncomputable section
namespace Cyclic.Sharp.Sparse.Shift
open Coord
open Coord.Resolution (Mat ev dot quad)
open Finset
set_option autoImplicit false

variable {ι κ : Type} {t : ι → ℕ} {r : ℕ}

@[ext] structure Elt (κ : Type) (t : ι → ℕ) (r : ℕ) where
  a : Vec r
  p : Point κ t ℝ
  B : ι → Vec r
  A : Mat r

def Integral (g : Elt κ t r) : Prop :=
  integral g.a ∧ Lattice g.p ∧ (∀ i, integral (g.B i)) ∧ ∀ q, Whole (g.A q)

variable [DecidableEq ι] (τ : ι)

def matrix (g : Elt κ t r) (i : ι) : Mat r := if i = τ then g.A else 0

@[simp] lemma matrix_top (g : Elt κ t r) : matrix τ g τ = g.A := if_pos rfl
lemma matrix_other (g : Elt κ t r) {i : ι} (h : i ≠ τ) : matrix τ g i = 0 := if_neg h

def eval (g : Elt κ t r) (u : Vec r) : Point κ t ℝ where
  x := g.p.x
  s := g.p.s
  tcoord := g.p.tcoord
  v i := ev (matrix τ g i) (g.B i) (g.p.v i) u

@[simp] lemma eval_zero (g : Elt κ t r) : eval τ g 0 = g.p :=
  Point.eq_of_fields rfl rfl rfl (funext fun _ => Resolution.ev_zero _ _ _)

def op (g h : Elt κ t r) : Elt κ t r where
  a := g.a + h.a
  p := target (eval τ g h.a) h.p
  B i := g.B i + h.B i + Resolution.lin (matrix τ g i) h.a
  A := g.A + h.A

@[simp] lemma op_a (g h : Elt κ t r) : (op τ g h).a = g.a + h.a := rfl

@[simp] lemma matrix_op (g h : Elt κ t r) (i : ι) :
    matrix τ (op τ g h) i = matrix τ g i + matrix τ h i := by
  by_cases e : i = τ <;> simp [matrix,e,op]

lemma op_eval (g h : Elt κ t r) (u : Vec r) :
    eval τ (op τ g h) u = target (eval τ g (u+h.a)) (eval τ h u) := by
  refine Point.eq_of_fields rfl rfl rfl ?_
  funext i
  simp only [eval,target,ev,matrix_op,Resolution.add_quad,Resolution.quad_add,
    Resolution.dot_add,Resolution.lin_symm (matrix τ g i) u h.a]
  simp only [op,eval,target,ev,Resolution.add_dot]
  ring

lemma ext_eval {g h : Elt κ t r} (ha : g.a = h.a) (he : ∀ u, eval τ g u = eval τ h u) : g = h := by
  have hp : g.p = h.p := by simpa using he 0
  have hv (i : ι) := Resolution.ev_unique (A := matrix τ g i) (A' := matrix τ h i)
    (B := g.B i) (B' := h.B i) (c := g.p.v i) (c' := h.p.v i)
    (fun u => congrArg (fun b => b.v i) (he u))
  exact Elt.ext ha hp (funext fun i => (hv i).2.1) (by simpa using (hv τ).1)

omit [DecidableEq ι] in
lemma target_assoc (g h k : Point κ t ℝ) :
    target (target g h) k = target g (target h k) := by
  apply Point.eq_of_fields
  · exact add_assoc _ _ _
  · exact add_assoc _ _ _
  · exact add_assoc _ _ _
  funext i
  simp only [target,Pi.add_apply,add_mul,mul_add,sum_add_distrib]
  ring

lemma op_assoc (g h k : Elt κ t r) : op τ (op τ g h) k = op τ g (op τ h k) := by
  apply ext_eval τ
  · exact add_assoc _ _ _
  intro u
  simp only [op_eval,op_a,target_assoc]
  rw [show u + k.a + h.a = u + (h.a+k.a) by abel]

lemma eval_integral (g : Elt κ t r) (hg : Integral g) {u : Vec r} (hu : integral u) :
    Lattice (eval τ g u) := by
  obtain ⟨_,⟨hx,hs,ht,hv⟩,hb,ha⟩ := hg
  refine ⟨hx,hs,ht,fun i => ?_⟩
  have hm (q) : Resolution.IsZ (matrix τ g i q) := by
    by_cases e : i = τ
    · rw [e,matrix_top]; exact ha q
    rw [matrix_other τ _ e]; exact Resolution.IsZ.zero
  exact Resolution.IsZ.add (Resolution.IsZ.add (hv i) (Resolution.dot_int (hb i) hu))
    (Resolution.quad_int hm hu)

lemma integral_eval (g : Elt κ t r) :
    Integral g ↔ integral g.a ∧ ∀ u, integral u → Lattice (eval τ g u) := by
  refine ⟨fun hg => ⟨hg.1,fun _ => eval_integral τ g hg⟩,?_⟩
  rintro ⟨ha,he⟩
  have hp : Lattice g.p := by simpa using he 0 integral_zero
  have hi (i : Fin r) : integral (axis i 1) := by simpa using axis_int i 1
  have hs (i j : Fin r) : integral (axis i 1 + axis j 1) :=
    fun l => Resolution.IsZ.add (hi i l) (hi j l)
  have hv (u : Vec r) (hu : integral u) (i : ι) :
      Whole (ev (matrix τ g i) (g.B i) (g.p.v i) u) := (he u hu).2.2.2 i
  refine ⟨ha,hp,?_,?_⟩
  · intro i j
    have h := (hv _ (hi j) i).sub (hp.2.2.2 i)
    simpa only [Resolution.ev_axis,add_sub_cancel_left] using! h
  · intro q
    induction q using Sym2.ind with
    | _ i j =>
      have h := (((hv _ (hs i j) τ).sub (hv _ (hi i) τ)).sub (hv _ (hi j) τ)).add
        (hv 0 integral_zero τ)
      rwa [Resolution.ev_second,matrix_top] at h

omit [DecidableEq ι] in
lemma target_integral {g h : Point κ t ℝ} (hg : Lattice g) (hh : Lattice h) :
    Lattice (target g h) :=
  ⟨fun j => (hg.1 j).add (hh.1 j),
    fun i j => (hg.2.1 i j).add (hh.2.1 i j),
    fun i j => (hg.2.2.1 i j).add (hh.2.2.1 i j),
    fun i => Resolution.IsZ.add ((hg.2.2.2 i).add (hh.2.2.2 i))
      (Resolution.IsZ.sum fun j => Resolution.IsZ.mul (hg.2.2.1 i j) (hh.2.1 i j))⟩

theorem op_integral {g h : Elt κ t r} (hg : Integral g) (hh : Integral h) :
    Integral (op τ g h) := by
  apply (integral_eval τ _).mpr
  refine ⟨fun i => Resolution.IsZ.add (hg.1 i) (hh.1 i),fun u hu => ?_⟩
  rw [op_eval]
  exact target_integral (eval_integral τ g hg (fun i => Resolution.IsZ.add (hu i) (hh.1 i)))
    (eval_integral τ h hh hu)

#print axioms op_eval
#print axioms op_assoc
#print axioms integral_eval
#print axioms op_integral
end Cyclic.Sharp.Sparse.Shift
