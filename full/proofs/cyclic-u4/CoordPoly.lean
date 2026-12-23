import CoordDefs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Inductions

/-! Substitution of coordinate laws into graded algebras of functions. -/
noncomputable section
namespace Cyclic.Coord
open Finset Polynomial
set_option autoImplicit false
variable {X : Type} {a d k l : ℕ}

/-- A degree bound on real functions, used for both discrete cubes and integer curves. -/
structure Grading (X : Type) where
  deg : ℕ → (X → ℝ) → Prop
  const : ∀ {k} (r : ℝ), deg k (fun _ => r)
  mono : ∀ {k l f}, k ≤ l → deg k f → deg l f
  add : ∀ {k f g}, deg k f → deg k g → deg k (fun x => f x + g x)
  mul : ∀ {k l f g}, deg k f → deg l g → deg (k+l) (fun x => f x * g x)

namespace Grading
variable (D : Grading X)

lemma scale {f} (r : ℝ) (hf : D.deg k f) : D.deg k (fun x => r * f x) := by
  simpa only [zero_add] using D.mul (D.const (k := 0) r) hf

lemma sub {f g} (hf : D.deg k f) (hg : D.deg k g) : D.deg k (fun x => f x - g x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using D.add hf (D.scale (-1) hg)

lemma sum {ι : Type} {f : ι → X → ℝ} {s : Finset ι} (h : ∀ i ∈ s, D.deg k (f i)) :
    D.deg k (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using D.const (k := k) 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact D.add (h i (mem_insert_self _ _)) (ih (fun j hj => h j (mem_insert_of_mem hj)))

lemma pow {f} (hf : D.deg 1 f) (n : ℕ) : D.deg n (fun x => (f x)^n) := by
  induction n with
  | zero => simpa using D.const (k := 0) 1
  | succ n ih => simp only [pow_succ]; exact D.mul ih hf

lemma eval {f} (hf : D.deg 1 f) (q : ℝ[X]) (hq : q.natDegree ≤ k) :
    D.deg k (fun x => q.eval (f x)) := by
  have he : ∀ x, q.eval (f x) = ∑ i ∈ range (q.natDegree+1), q.coeff i * (f x)^i := by
    intro x
    conv => lhs; rw [q.as_sum_range_C_mul_X_pow, eval_finsetSum]
    simp
  simp only [he]
  exact D.sum (f := fun i x => q.coeff i * (f x)^i)
    (fun i hi => D.mono ((Nat.le_of_lt_succ (mem_range.mp hi)).trans hq)
      (D.scale _ (D.pow hf i)))

variable {G : Model d} {p q : X → Vec d}

lemma cross {f} (hf : Cross G.w k f) (hp : ∀ i, D.deg (G.w i) (fun x => p x i))
    (hq : ∀ i, D.deg (G.w i) (fun x => q x i)) :
    D.deg k (fun x => f (p x) (q x)) := by
  induction hf with
  | zero => exact D.const 0
  | pair i j => exact D.mul (hp i) (hq j)
  | left i _ ih => exact D.mul (hp i) ih
  | right i _ ih => exact D.mul (hq i) ih
  | scale r _ ih => exact D.scale r ih
  | add _ _ ih ig => exact D.add ih ig
  | mono h _ ih => exact D.mono h ih

lemma prod (hp : ∀ i, D.deg (G.w i) (fun x => p x i))
    (hq : ∀ i, D.deg (G.w i) (fun x => q x i)) (i : Fin d) :
    D.deg (G.w i) (fun x => G.mul (p x) (q x) i) := by
  simpa only [sub_add_cancel] using D.add (D.cross (G.law i) hp hq) (D.add (hp i) (hq i))

lemma inv (hp : ∀ i, D.deg (G.w i) (fun x => p x i)) (i : Fin d) :
    D.deg (G.w i) (fun x => G.inv (p x) i) := by
  suffices ∀ n i, D.deg (G.w i) (fun x => G.solve (p x) n i) from this 3 i
  intro n
  induction n with
  | zero => exact fun _ => D.const 0
  | succ n ih => exact fun j => D.sub (ih j) (D.prod hp ih j)

end Grading

namespace BoolPoly
variable {f g : Vertex a → ℝ}

lemma const (r : ℝ) : BoolPoly (a := a) k (fun _ => r) := by
  simpa [mono] using term (a := a) (k := k) ∅ (by simp) r

lemma weak (h : k ≤ l) (hf : BoolPoly k f) : BoolPoly l f := by
  induction hf with
  | term s hs r => exact term _ (hs.trans h) r
  | add _ _ ih ig => exact ih.add ig

lemma mul_term {s : Vertex a} (hs : s.card ≤ k) (r : ℝ) (hg : BoolPoly l g) :
    BoolPoly (k+l) (fun t => r * mono s t * g t) := by
  induction hg with
  | term u hu b =>
    have e : (fun t => r * mono s t * (b * mono u t)) =
        (fun t => (r*b) * mono (s ∪ u) t) := by
      funext t
      by_cases h : s ⊆ t <;> by_cases h' : u ⊆ t <;> simp [mono, union_subset_iff, h, h']
    rw [e]
    exact term _ ((card_union_le _ _).trans (Nat.add_le_add hs hu)) _
  | add _ _ ih ig => simp only [mul_add]; exact ih.add ig

lemma mul (hf : BoolPoly k f) (hg : BoolPoly l g) :
    BoolPoly (k+l) (fun t => f t * g t) := by
  induction hf with
  | term _ hs r => exact mul_term hs r hg
  | add _ _ ih ig => simp only [add_mul]; exact ih.add ig

def grading (a : ℕ) : Grading (Vertex a) where
  deg := BoolPoly
  const := const
  mono := weak
  add := add
  mul := mul

lemma sub (hf : BoolPoly k f) (hg : BoolPoly k g) : BoolPoly k (fun t => f t - g t) :=
  (grading a).sub hf hg

lemma scale (hf : BoolPoly k f) (r : ℝ) : BoolPoly k (fun t => r * f t) :=
  (grading a).scale r hf

lemma affine_poly (x : ℤ) (h : Fin a → ℤ) : BoolPoly 1 (fun t => ((affine x h t : ℤ) : ℝ)) := by
  have hs : BoolPoly 1 (fun t => ∑ j : Fin a, (h j : ℝ) * mono {j} t) :=
    (grading a).sum (f := fun j t => (h j : ℝ) * mono {j} t)
      (fun j _ => term _ (by simp) _)
  have e (t : Vertex a) : ∑ j : Fin a, (h j : ℝ) * mono {j} t = ∑ j ∈ t, (h j : ℝ) := by
    simp only [mono, singleton_subset_iff, mul_ite, mul_one, mul_zero]
    rw [sum_ite_mem, univ_inter]
  simp only [e] at hs
  simp only [affine, Int.cast_add, Int.cast_sum]
  exact (const _).add hs

lemma face_poly (s t : Vertex a) (r : ℝ) :
    BoolPoly (s.card + t.card) (fun u => if s ⊆ u ∧ Disjoint t u then r else 0) := by
  induction t using Finset.induction_on with
  | empty => simpa [mono] using term s le_rfl r
  | @insert j t hj ih =>
    have hn : BoolPoly 1 (fun u : Vertex a => if j ∉ u then 1 else 0) := by
      have he : (fun u : Vertex a => if j ∉ u then (1 : ℝ) else 0) =
          (fun u => 1 - 1 * mono {j} u) := by
        funext u
        by_cases h : j ∈ u <;> simp [mono, h]
      rw [he]
      exact (const _).sub (term _ (by simp) _)
    rw [card_insert_of_notMem hj, ← Nat.add_assoc]
    convert ih.mul hn using 1
    funext u
    by_cases h : j ∈ u <;> simp [disjoint_insert_left, h]

end BoolPoly

def curveGrading : Grading ℤ where
  deg k f := ∃ q : ℝ[X], q.natDegree ≤ k ∧ ∀ n : ℤ, f n = q.eval (n : ℝ)
  const r := ⟨C r, by simp, by simp⟩
  mono := by
    rintro k l f h ⟨q,hq,e⟩
    exact ⟨q,hq.trans h,e⟩
  add := by
    rintro k f g ⟨q,hq,e⟩ ⟨r,hr,e'⟩
    exact ⟨q+r, (natDegree_add_le _ _).trans (max_le hq hr), by simp [e,e']⟩
  mul := by
    rintro k l f g ⟨q,hq,e⟩ ⟨r,hr,e'⟩
    exact ⟨q*r, natDegree_mul_le.trans (Nat.add_le_add hq hr), by simp [e,e']⟩

namespace Model
variable {G : Model d} {f g : ℤ → Vec d}

lemma Curve.mul (hf : G.Curve f) (hg : G.Curve g) : G.Curve (fun n => G.mul (f n) (g n)) :=
  curveGrading.prod (G := G) (p := f) (q := g) hf hg

lemma Curve.inv (hf : G.Curve f) : G.Curve (fun n => G.inv (f n)) :=
  curveGrading.inv (G := G) (p := f) hf

lemma curve_const (G : Model d) (x : Vec d) : G.Curve (fun _ => x) :=
  fun i => curveGrading.const (x i)

end Model
#print axioms Grading.prod
#print axioms Grading.inv
#print axioms Model.Curve.mul
#print axioms Model.Curve.inv
end Cyclic.Coord
