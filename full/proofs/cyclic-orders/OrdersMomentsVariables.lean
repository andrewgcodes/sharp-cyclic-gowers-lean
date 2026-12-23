import OrdersMomentsExpression

/-! The variable and coefficient maps of the three cubes of a split.
A fresh variable is inserted just after the base. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube Nil
open scoped Classical BigOperators
set_option autoImplicit false

namespace Reduce
open Moments (grow tail)
variable {e k n : ℕ} {I H : Type} [Fintype I] [DecidableEq I] [AddCommGroup H]

abbrev Var (k : ℕ) := Option (Fin k)
abbrev Vars (k : ℕ) := Option (Var k)
def tuple (c : Params k H) : Var k → H := fun i => i.elim c.2 c.1
def splitTuple (z : Params k H × H) : Vars k → H :=
  fun i => i.elim z.1.2 (fun j => j.elim z.2 z.1.1)

def splitEquiv (k : ℕ) (H : Type) : (Params k H × H) ≃ (Vars k → H) :=
  ⟨fun z i => i.elim z.1.2 (fun j => j.elim z.2 z.1.1),
   fun x => ((fun i => x (some (some i)),x none),x (some none)),
   fun _ => rfl,by intro x; funext i; rcases i with _|(_|i) <;> rfl⟩

def casesLin (p : Var k → ℤ) (b : ℤ) : Vars k → ℤ :=
  fun i => i.elim (p none) (fun j => j.elim b (fun l => p (some l)))

def parentLin (i : Fin k) (p : Var k → ℤ) := casesLin p (p (some i))
def firstLin (p : Var k → ℤ) := casesLin p 0
def secondLin (i : Fin k) (p : Var k → ℤ) :=
  casesLin (Function.update p (some i) (p none)) (p (some i))

lemma tuple_points {c : Params k H} (i : Var k) : tuple c i ∈ points c := by
  cases i with
  | none => exact mem_points_base _
  | some j => exact mem_points_step _ _

lemma points_tuple (c : Params k H) : points c = univ.image (tuple c) := by
  ext x
  constructor
  · intro hx
    simp [points,inputs,args] at hx
    rcases hx with rfl|⟨j,rfl⟩
    · exact mem_image.mpr ⟨none,mem_univ _,rfl⟩
    · exact mem_image.mpr ⟨some j,mem_univ _,rfl⟩
  · intro hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact tuple_points _

lemma lin_tuple (p : Var k → ℤ) (c : Params k H) :
    lin p (tuple c) = p none • c.2 + ∑ i, p (some i) • c.1 i := by
  rw [lin,Fintype.sum_option]; rfl

lemma lin_split (p : Var k → ℤ) (z : ℤ) (c : Params k H) (b : H) :
    lin (casesLin p z) (splitTuple (c,b)) =
      p none • c.2 + (z • b + ∑ i, p (some i) • c.1 i) := by
  rw [lin,Fintype.sum_option,Fintype.sum_option]; rfl

lemma parent_eval (i : Fin k) (p : Var k → ℤ) (c : Params k H) (b : H) :
    lin (parentLin i p) (splitTuple (c,b)) = lin p (tuple (grow i c b)) := by
  rw [parentLin,lin_split,lin_tuple]
  simp only [grow,Pi.add_apply,smul_add,sum_add_distrib,Moments.pin,smul_ite,smul_zero,
    sum_ite_eq',mem_univ,if_true]
  abel

lemma first_eval (p : Var k → ℤ) (c : Params k H) (b : H) :
    lin (firstLin p) (splitTuple (c,b)) = lin p (tuple c) := by
  rw [firstLin,lin_split,lin_tuple,zero_smul,zero_add]

lemma second_eval (i : Fin k) (p : Var k → ℤ) (c : Params k H) (b : H) :
    lin (secondLin i p) (splitTuple (c,b)) = lin p (tuple (tail i c b)) := by
  rw [secondLin,lin_split,lin_tuple,tail]
  simp only [Function.update_of_ne (show (none : Var k) ≠ some i from by simp),smul_add]
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add univ
    (fun j => p (some j) • Function.update c.1 i b j) (mem_univ i)]
  have he : (∑ j ∈ univ.erase i, Function.update p (some i) (p none) (some j) • c.1 j) =
      ∑ j ∈ univ.erase i, p (some j) • Function.update c.1 i b j := by
    apply sum_congr rfl
    intro j hj
    simp [(mem_erase.mp hj).1]
  rw [he,Function.update_self,Function.update_self]
  abel

lemma span_coeff {p : I → ℤ} (h : ∀ i, (p i).natAbs ≤ n) :
    Span (axes I) (Fintype.card I*n) p := by
  have hp : p = ∑ i, p i • dir i := by
    ext i; simp [Finset.sum_apply,dir]
  have hs (i : I) : Span (axes I) n (p i • dir i) :=
    ((Span.atom (mem_image_of_mem _ (mem_univ _))).zsmul _).mono (by simpa using h i)
  rw [hp,← card_univ]
  exact Span.sum (fun i _ => hs i)

lemma parent_span {p : Var k → ℤ} (hp : Span (axes (Var k)) n p) (i : Fin k) :
    Span (axes (Vars k)) ((k+2)*n) (parentLin i p) := by
  have hc : Fintype.card (Vars k) = k+2 := by simp [Vars,Var]
  rw [← hc]
  apply span_coeff
  rintro (_|(_|j)) <;> exact coeff_span hp _

lemma first_span {p : Var k → ℤ} (hp : Span (axes (Var k)) n p) :
    Span (axes (Vars k)) ((k+2)*n) (firstLin p) := by
  have hc : Fintype.card (Vars k) = k+2 := by simp [Vars,Var]
  rw [← hc]
  apply span_coeff
  rintro (_|(_|j))
  · exact coeff_span hp none
  · exact Nat.zero_le _
  · exact coeff_span hp (some j)

lemma second_span {p : Var k → ℤ} (hp : Span (axes (Var k)) n p) (i : Fin k) :
    Span (axes (Vars k)) ((k+2)*n) (secondLin i p) := by
  have hc : Fintype.card (Vars k) = k+2 := by simp [Vars,Var]
  rw [← hc]
  apply span_coeff
  rintro (_|(_|j))
  · simpa [secondLin,casesLin] using coeff_span hp none
  · exact coeff_span hp (some i)
  · by_cases hj : j = i
    · subst j; simpa [secondLin,casesLin] using coeff_span hp none
    · simpa [secondLin,casesLin,hj] using coeff_span hp (some j)

end Reduce
#print axioms Reduce.second_eval
end Cyclic.Orders.Agreement
end
