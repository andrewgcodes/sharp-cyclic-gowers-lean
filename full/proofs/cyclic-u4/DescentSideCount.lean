import DescentSideFibres
import DescentSideEncode

/-! Varying the right factors above independent left factors produces
many different sums. Each coefficient of an n-term sum in a box has at
most 2 n ⌊T⌋ + 1 possibilities. -/
noncomputable section
namespace Cyclic.DescentSide
open Counting DescentSharp Finset Denom.Exact
open scoped Classical
set_option autoImplicit false

variable {n b d : ℕ} {T : ℝ} {E : Set (Grid n b)}
variable {X : Fin n → Word n b} {w : Index n → ℤ}

/-- An integral box with real side parameter T, allowing arbitrary
rational generators and nonunique expressions. -/
def Boxed (T : ℝ) (P : Fin d → ℚ) (t : ℤ) : Prop :=
  ∃ z : Fin d → ℤ, (∀ j, (z j).natAbs ≤ T) ∧ (t : ℚ) = ev P z

lemma right_unique (hi : LinearIndependent ℚ (fun i => digit (X i)))
    {Y Z : Fin n → Word n b}
    (h : tensorSum (fun i => (X i,Y i)) = tensorSum (fun i => (X i,Z i))) :
    Y = Z := by
  have he (j : Fin n) : (fun i => digit (Y i) j) = (fun i => digit (Z i) j) := by
    apply hi.fintypeLinearCombination_injective
    funext k
    simp only [Fintype.linearCombination_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    simpa only [tensorSum,term,mul_comm] using congrFun h (k,j)
  funext i j
  exact Fin.ext (Nat.cast_injective (congrFun (he j) i))

def totals {d : ℕ} (z : Fin n → Fin d → ℤ) (j : Fin d) : ℤ := ∑ i, z i j

lemma ev_totals (P : Fin d → ℚ) (z : Fin n → Fin d → ℤ) :
    ev P (totals z) = ∑ i, ev P (z i) := by
  simp only [ev,totals,zsmul_eq_mul,Int.cast_sum,sum_mul]
  rw [sum_comm]

abbrev Interval (r : ℕ) := ↥(Finset.Icc (-(r:ℤ)) (r:ℤ))

lemma interval_card (r : ℕ) : Fintype.card (Interval r) = 2*r + 1 := by
  rw [Fintype.card_coe,Int.card_Icc]
  omega

lemma total_bound {z : Fin n → Fin d → ℤ} (h : ∀ i j, (z i j).natAbs ≤ T) (j : Fin d) :
    totals z j ∈ Finset.Icc (-((n*⌊T⌋₊ : ℕ) : ℤ)) ((n*⌊T⌋₊ : ℕ) : ℤ) := by
  have he : (totals z j).natAbs ≤ n*⌊T⌋₊ := by
    apply (Int.natAbs_sum_le _ _).trans
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => Nat.le_floor (h i j))
  rw [mem_Icc,← abs_le,Int.abs_eq_natAbs]
  exact_mod_cast he

lemma choices_bound (hw : Separates b w) (hi : LinearIndependent ℚ (fun i => digit (X i)))
    (P : Fin d → ℚ) (hP : ∀ t ∈ E, Boxed T P (label w t)) :
    Fintype.card (Choices E X) ≤ (2*n*⌊T⌋₊+1)^d := by
  choose z hz he using fun (Y : Choices E X) (i : Fin n) => hP (X i,(Y i).val) (Y i).property
  let f : Choices E X → Fin d → Interval (n*⌊T⌋₊) := fun Y j =>
    ⟨totals (z Y) j,total_bound (hz Y) j⟩
  have hf : Function.Injective f := by
    intro Y Z h
    have hu : totals (z Y) = totals (z Z) := funext fun j => congrArg Subtype.val (congrFun h j)
    have hs : (∑ i, (label w (X i,(Y i).val) : ℚ)) =
        ∑ i, (label w (X i,(Z i).val) : ℚ) := by
      simp only [he,← ev_totals,hu]
    have hr := right_unique (Y := fun i => (Y i).val) (Z := fun i => (Z i).val)
      hi (hw _ _ hs)
    exact funext fun i => Subtype.ext (congrFun hr i)
  simpa only [Fintype.card_fun,interval_card,Fintype.card_fin,mul_assoc] using
    Fintype.card_le_of_injective f hf

theorem count (hn : 1 ≤ n) (hb : 0 < b) (hw : Separates b w) (hE : DescentSharp.Dense E)
    (P : Fin d → ℚ) (hP : ∀ t ∈ E, Boxed T P (label w t)) :
    b^((n-1)*n) ≤ (2*n*⌊T⌋₊+1)^d := by
  obtain ⟨X,hX,hi⟩ := independent_left hE
  exact (many_choices hn hb hX).trans (choices_bound hw hi P hP)

#print axioms right_unique
#print axioms count

end Cyclic.DescentSide
