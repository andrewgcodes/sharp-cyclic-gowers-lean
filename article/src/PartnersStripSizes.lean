import ShortLiftWeighted
import PartnersStripDefs

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Partners.Strip
open Counting Cube
set_option autoImplicit false

variable {G : Type} [AddCommGroup G] [Fintype G] {V : Type} [AddCommGroup V]
  {a b d k l m n p : ℕ} {f g : G → ℝ} {B U : G → G → ℝ}
  {F R : Finset (G → ℝ)} {D : Finset ℝ} {T : G → Finset ℝ}
  {P : Fin d → G → ℝ} {ω : G → G → Fin d → ℤ} {ψ : G → Fin d → ℚ}


def Few {I : Type} (n : ℕ) (S : Finset I) := len S ≤ (2:ℝ)^n

namespace Few
variable {I J : Type} {S : Finset I} {L M : Finset V}

lemma mono (h : Few n S) (h' : n ≤ m) : Few m S :=
  le_trans h (pow_le_pow_right₀ (by norm_num) h')

lemma sub {S' : Finset I} (h : Few n S) (h' : S' ⊆ S) : Few n S' := (len_mono h').trans h

lemma one (v : I) : Few 0 {v} := by simp [Few,len]

lemma image [DecidableEq J] (h : Few n S) (f : I → J) : Few n (S.image f) :=
  (len_image _ _).trans h

lemma pair {S' : Finset J} (h : Few n S) (h' : Few m S') : Few (n+m) (S ×ˢ S') := by
  rw [Few,len_prod,pow_add]
  exact mul_le_mul h h' (len_nonneg _) (by positivity)

lemma biUnion [DecidableEq J] (h : Few n S) {f : I → Finset J}
    (hf : ∀ x ∈ S, Few m (f x)) : Few (n+m) (S.biUnion f) := by
  rw [Few,pow_add]
  exact (len_biUnion S f hf).trans (mul_le_mul_of_nonneg_right h (by positivity))

lemma union [DecidableEq I] {S' : Finset I} (h : Few n S) (h' : Few n S') :
    Few (n+1) (S ∪ S') := by
  rw [Few,pow_succ,mul_two]
  exact (len_union _ _).trans (add_le_add h h')

lemma add [DecidableEq V] (h : Few n L) (h' : Few m M) : Few (n+m) (L+M) := by
  rw [Few,pow_add]
  exact (len_add _ _).trans (mul_le_mul h h' (len_nonneg _) (by positivity))

lemma minus [DecidableEq V] (h : Few n L) (h' : Few m M) : Few (n+m) (L-M) := by
  rw [Few,pow_add]
  exact (len_sub _ _).trans (mul_le_mul h h' (len_nonneg _) (by positivity))

omit [AddCommGroup G] [Fintype G] in
lemma atPt (h : Few n F) (x : G) : Few n (Cube.atPt F x) := (at_len F x).trans h

lemma pi {A : Fin d → Finset I} (h : ∀ i, Few n (A i)) :
    Few (n*d) (Fintype.piFinset A) := by
  rw [Few,len,Fintype.card_piFinset,Nat.cast_prod,pow_mul]
  exact (prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => h i)).trans_eq
    (by rw [prod_const,card_univ,Fintype.card_fin])

lemma integer (n : ℕ) :
    Few (n+2) (Icc (-(2^n:ℤ)) (2^n:ℤ)) := by
  have h : (Icc (-(2^n:ℤ)) (2^n:ℤ)).card ≤ 2^(n+2) := by
    rw [Int.card_Icc,pow_add]
    have hp : 1 ≤ (2:ℕ)^n := Nat.one_le_two_pow
    rw [show (2:ℤ)^n = ((2^n:ℕ):ℤ) by simp]
    omega
  unfold Few len
  exact_mod_cast h

lemma integer_mem {z : ℤ} (h : z.natAbs ≤ 2^n) : z ∈ Icc (-(2^n:ℤ)) (2^n:ℤ) := by
  rw [mem_Icc,show (2:ℤ)^n = ((2^n:ℕ):ℤ) by simp]
  omega

omit [AddCommGroup G] in
lemma values_of {f : G → I} (h : Few n S) (hm : ∀ x, f x ∈ S) : Few n (values f) := by
  apply h.sub
  intro v hv
  obtain ⟨x,_,rfl⟩ := mem_image.mp hv
  exact hm _

end Few

def LowDefect (n : ℕ) (f : G → ℝ) := Few n (defects f)

namespace LowDefect

lemma mono (h : LowDefect n f) (h' : n ≤ m) : LowDefect m f := Few.mono h h'

lemma add (h : LowDefect n f) (h' : LowDefect m g) : LowDefect (n+m) (f+g) := by
  rw [LowDefect,Few,pow_add]
  exact (def_len_add _ _).trans (mul_le_mul h h' (len_nonneg _) (by positivity))

lemma sub (h : LowDefect n f) (h' : LowDefect m g) : LowDefect (n+m) (f-g) := by
  rw [LowDefect,Few,pow_add]
  exact (def_len_sub _ _).trans (mul_le_mul h h' (len_nonneg _) (by positivity))

lemma scale (h : LowDefect n f) (c : ℚ) : LowDefect n (c • f) := by
  apply ((Few.image h (fun v => c • v))).sub
  intro v hv
  obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp hv
  exact mem_image.mpr ⟨_,defect_mem f x y,by simp [defect,smul_add,smul_sub]⟩

lemma sum {I : Type} (s : Finset I) (F : I → G → ℝ)
    (h : ∀ i, LowDefect n (F i)) : LowDefect (n*s.card) (∑ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty,card_empty,Nat.mul_zero]
    apply (Few.one (0:ℝ)).sub
    intro v hv
    obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp hv
    simp [defect]
  | @insert i s hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,mul_add,mul_one,add_comm (n*s.card)]
    exact (h i).add ih

lemma combo (h : ∀ i, LowDefect n (P i)) (z : Fin d → ℤ) :
    LowDefect (n*d) (∑ i, z i • P i) := by
  simpa only [card_univ,Fintype.card_fin,Int.cast_smul_eq_zsmul] using
    sum univ (fun i => (z i:ℚ) • P i) (fun i => (h i).scale _)

lemma differences (h : ∀ i, LowDefect n (B i)) (he : Short.Lift.Differences B d f) :
    LowDefect ((n+n)*d) f := by
  obtain ⟨u,v,c,rfl⟩ := he
  simpa only [card_univ,Fintype.card_fin] using sum univ _ (fun i =>
    ((h (u i)).sub (h (v i))).scale (c i))

lemma union (h : Few n F) (hf : ∀ f ∈ F, LowDefect m f) : Few (n+m) (errors F) :=
  h.biUnion hf

end LowDefect

#print axioms LowDefect.differences
#print axioms Few.pi

end Cyclic.Partners.Strip
end
