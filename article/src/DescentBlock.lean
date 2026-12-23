import DescentGroup
import PartnersStripResidue

/-! Rational block certificates and their assembly into one model. -/
noncomputable section
namespace Cyclic.Descent
open Coord Finset Partners.Strip
set_option autoImplicit false

variable {a k l m : ℕ}

def Poly (k : ℕ) (f : Vertex a → ℚ) : Prop :=
  BoolPoly k (fun u => (f u : ℝ))

namespace Poly
variable {f g : Vertex a → ℚ}

lemma const (c : ℚ) : Poly (a := a) k (fun _ => c) :=
  BoolPoly.const _

lemma weak (h : k ≤ l) (hf : Poly k f) : Poly l f := BoolPoly.weak h hf

lemma add (hf : Poly k f) (hg : Poly k g) : Poly k (fun u => f u + g u) := by
  simp only [Poly,Rat.cast_add]
  exact BoolPoly.add hf hg

lemma mul (hf : Poly k f) (hg : Poly l g) : Poly (k+l) (fun u => f u * g u) := by
  simp only [Poly,Rat.cast_mul]
  exact BoolPoly.mul hf hg

lemma scale (hf : Poly k f) (c : ℚ) : Poly k (fun u => c * f u) := by
  simp only [Poly,Rat.cast_mul]
  exact BoolPoly.scale hf _

lemma sum {A : Type} [Fintype A] (F : A → Vertex a → ℚ) (h : ∀ i, Poly k (F i)) :
    Poly k (fun u => ∑ i, F i u) := by
  simp only [Poly,Rat.cast_sum]
  exact (BoolPoly.grading a).sum (f := fun i u => (F i u : ℝ)) (fun i _ => h i)

lemma indicator (i : Fin a) : Poly 1 (fun u => if i ∈ u then 1 else 0) := by
  simpa [Poly,mono,apply_ite Rat.cast] using BoolPoly.term (a := a) (k := 1) {i} (by simp) 1

end Poly

structure Block (A : Type) where
  s : A → ℚ
  t : A → ℚ
  z : ℚ

namespace Block
variable {A : Type}

def Bounded (m : ℕ) (b : Block A) : Prop :=
  (∀ i, |b.s i| ≤ (2:ℚ)^m) ∧ (∀ i, |b.t i| ≤ (2:ℚ)^m) ∧ |b.z| ≤ (2:ℚ)^m

def Compatible [Fintype A] (c b : Block A) : Prop :=
  (∀ i, Whole (b.s i - c.s i)) ∧ (∀ i, Whole (b.t i - c.t i)) ∧
    Whole (b.z - c.z - ∑ i, c.t i * (b.s i - c.s i))

def Coherent (c : Vertex a → Block A) : Prop :=
  (∀ i, Poly 1 (fun u => (c u).s i)) ∧ (∀ i, Poly 1 (fun u => (c u).t i)) ∧
    Poly 2 (fun u => (c u).z)

variable {U : Type} [AddCommGroup U] [Fintype A]

def Polynomial (b : U → Block A) : Prop :=
  ∀ (a : ℕ) (x : U) (h : Fin a → U), ∃ c : Vertex a → Block A, Coherent c ∧
    ∀ u, Compatible (c u) (b (affine x h u))

def Provides (A : Type) [Fintype A] (m : ℕ) (g : U → ℚ) : Prop :=
  ∃ b : U → Block A, Polynomial b ∧ (∀ x, Bounded m (b x)) ∧ ∀ x, (b x).z = g x

open Cyclic.Descent.Group
variable {I : Type} [Fintype I]

def join (b : I → Block A) : Vec (dim I A) :=
  pack (fun i a => ((b i).s a : ℝ)) (fun i a => ((b i).t a : ℝ)) (fun i => ((b i).z : ℝ))

@[simp] lemma join_s (b : I → Block A) (i : I) (a : A) :
    join b (S i a) = ((b i).s a : ℝ) := pack_s _ _ _ _ _
@[simp] lemma join_t (b : I → Block A) (i : I) (a : A) :
    join b (T i a) = ((b i).t a : ℝ) := pack_t _ _ _ _ _
@[simp] lemma join_z (b : I → Block A) (i : I) :
    join b (Group.Z A i) = ((b i).z : ℝ) := pack_z _ _ _ _

lemma join_bound (b : I → Block A) (hb : ∀ i, Bounded m (b i)) :
    ‖join b‖ ≤ (2:ℝ)^m := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro k
  rw [Real.norm_eq_abs]
  apply casesIndex _ _ _ k
  · intro i a
    rw [join_s]
    exact_mod_cast (hb i).1 a
  · intro i a
    rw [join_t]
    exact_mod_cast (hb i).2.1 a
  · intro i
    rw [join_z]
    exact_mod_cast (hb i).2.2

lemma join_integral (b : I → Block A) (hs : ∀ i a, Whole ((b i).s a))
    (ht : ∀ i a, Whole ((b i).t a)) (hz : ∀ i, Whole ((b i).z)) :
    integral (join b) := by
  intro k
  apply casesIndex _ _ _ k
  · intro i a
    obtain ⟨z,e⟩ := hs i a
    exact ⟨z,by rw [join_s,e,Rat.cast_intCast]⟩
  · intro i a
    obtain ⟨z,e⟩ := ht i a
    exact ⟨z,by rw [join_t,e,Rat.cast_intCast]⟩
  · intro i
    obtain ⟨z,e⟩ := hz i
    exact ⟨z,by rw [join_z,e,Rat.cast_intCast]⟩

def correction (c b : Block A) : Block A :=
  ⟨fun i => b.s i - c.s i, fun i => b.t i - c.t i,
    b.z - c.z - ∑ i, c.t i * (b.s i - c.s i)⟩

lemma join_equiv (c b : I → Block A) (h : ∀ i, Compatible (c i) (b i)) :
    (model I A).EquivMod (join c) (join b) := by
  refine Coord.Model.equiv_iff.mpr ⟨join (fun i => correction (c i) (b i)),
    join_integral _ (fun i => (h i).1) (fun i => (h i).2.1) (fun i => (h i).2.2), ?_⟩
  change Group.prod _ _ = join b
  funext k
  apply casesIndex _ _ _ k
  · intro i a
    simp only [prod_s,join_s,correction,Rat.cast_sub]
    abel
  · intro i a
    simp only [prod_t,join_t,correction,Rat.cast_sub]
    abel
  · intro i
    simp only [prod_z,join_z,dot,join_t,join_s,correction,Rat.cast_sub,Rat.cast_sum,Rat.cast_mul]
    abel

lemma join_cube (c : I → Vertex a → Block A) (hc : ∀ i, Coherent (c i)) :
    (model I A).Cube (fun u => join (fun i => c i u)) := by
  apply (Coord.Model.cube_iff _ _).mpr
  intro k
  change BoolPoly (wt k) _
  apply casesIndex _ _ _ k
  · intro i a
    simp only [wt_s,join_s]
    exact (hc i).1 a
  · intro i a
    simp only [wt_t,join_t]
    exact (hc i).2.1 a
  · intro i
    simp only [wt_z,join_z]
    exact (hc i).2.2

theorem join_polynomial (b : I → U → Block A) (hb : ∀ i, Polynomial (b i)) :
    (model I A).Polynomial (fun x => join (fun i => b i x)) := by
  intro a x h
  choose c hc he using fun i => hb i a x h
  exact ⟨_,join_cube c hc,fun u => join_equiv _ _ (fun i => he i u)⟩

#print axioms join_equiv
#print axioms join_polynomial

end Block
end Cyclic.Descent
