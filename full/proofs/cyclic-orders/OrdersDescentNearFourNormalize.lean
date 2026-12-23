import OrdersDescentNearFourDefs
import OrdersUnitsNearFourOrbit
import OrdersApexNearFourSite

/-! Bounded translations before packing samples. In a gate row
round the unmarked entries independently. In the pair rows retain
the exact translation by the negative fractional visible vector,
including its quadratic entries. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Align
open Finset
open scoped Classical Matrix
set_option autoImplicit false
variable {r s : ℕ}

def gate : Letter r s → Prop
  | .last | .y _ => True
  | _ => False

def valid (M : ShearMatrix r s) := (shear r s).Valid 1 (fun _ => M)

lemma valid.mul {M N : ShearMatrix r s} (hM : valid M) (hN : valid N) :
    valid (M*N) := Pattern.Valid.mul hM hN

lemma valid.off {M : ShearMatrix r s} (hM : valid M) {i j : Letter r s}
    (h : ¬i.edge j) : M i j = if i=j then 1 else 0 := Pattern.Valid.off hM 0 i j h

lemma gap {i j : Letter r s} (hi : gate i) (he : i.edge j) (hn : ¬i.mark j) :
    i.wt = j.wt + 1 := by
  cases i <;> cases j <;> simp_all [Letter.wt,Letter.edge,Letter.mark,gate]

lemma downstream {i j : Letter r s} (hi : ¬gate i) (he : i.edge j) : ¬gate j := by
  cases i <;> cases j <;> simp_all [Letter.edge,gate]

lemma valid.additive {M N : ShearMatrix r s} (hM : valid M) (hN : valid N)
    {i j : Letter r s} (he : i.edge j) (hg : i.wt = j.wt+1) :
    (M*N) i j = M i j + N i j := by
  have hn := (shear r s).ne he
  have hm : M i i = 1 := by
    rw [hM.off (fun h => (shear r s).ne h rfl),if_pos rfl]
  have hnn : N j j = 1 := by
    rw [hN.off (fun h => (shear r s).ne h rfl),if_pos rfl]
  rw [Matrix.mul_apply,← add_sum_erase _ _ (mem_univ j),
    ← add_sum_erase _ _ (mem_erase.mpr ⟨hn,mem_univ i⟩),hm,hnn,mul_one,one_mul]
  suffices (∑ a ∈ (univ.erase j).erase i, M i a * N a j) = 0 by rw [this,add_zero]
  refine sum_eq_zero fun a ha => ?_
  obtain ⟨hai,haj⟩ := mem_erase.mp ha
  by_cases h : i.edge a
  · have h' : ¬a.edge j := by
      intro h'
      have h₁ : a.wt < i.wt := (shear r s).drop h
      have h₂ : j.wt < a.wt := (shear r s).drop h'
      omega
    rw [hN.off h', if_neg (mem_erase.mp haj).1,mul_zero]
  rw [hM.off h,if_neg hai.symm,zero_mul]

def left (M : ShearMatrix r s) : ShearMatrix r s :=
  Matrix.of fun i j =>
    if gate i then
      if i.edge j then (if i.mark j then 0 else Int.fract (M i j))
      else (if i=j then 1 else 0)
    else M i j

def right (M : ShearMatrix r s) : ShearMatrix r s :=
  Matrix.of fun i j => if gate i ∧ i.edge j ∧ ¬ i.mark j then (⌊M i j⌋ : ℝ)
    else (if i=j then 1 else 0)

lemma valid.left_valid {M : ShearMatrix r s} (hM : valid M) : valid (left M) := by
  refine ⟨fun _ i j h => ?_, fun _ _ _ _ _ => rfl⟩
  change ¬i.edge j at h
  simp [left,h,hM.off h]

lemma right_valid (M : ShearMatrix r s) : valid (right M) := by
  refine ⟨fun _ i j h => ?_, fun _ _ _ _ _ => rfl⟩
  change ¬i.edge j at h
  simp [right,h]

lemma right_int (M : ShearMatrix r s) (i j) : ∃ z : ℤ, right M i j = (z:ℝ) := by
  simp only [right,Matrix.of_apply]
  split
  · exact ⟨_,rfl⟩
  split
  · exact ⟨1,by simp⟩
  · exact ⟨0,by simp⟩

lemma valid.ungated {M N : ShearMatrix r s} (hN : valid N) {i : Letter r s} (hi : ¬gate i)
    (j : Letter r s) : (N * right M) i j = N i j := by
  conv => rhs; rw [← Matrix.mul_one N]
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : gate a
  · have hne : i ≠ a := by rintro rfl; exact hi h
    rw [hN.off (fun he => downstream hi he h),if_neg hne,zero_mul,zero_mul]
  simp [right,h,Matrix.one_apply]

theorem aligned {M N : ShearMatrix r s} (hM : valid M) (hN : valid N) (i j : Letter r s)
    (hn : ¬i.mark j) : (left M * N * right M) i j = (M*N) i j := by
  by_cases hi : gate i
  · by_cases he : i.edge j
    · have hg := gap hi he hn
      rw [(hM.left_valid.mul hN).additive (right_valid _) he hg,
          hM.left_valid.additive hN he hg,hM.additive hN he hg]
      simp only [left,right,Matrix.of_apply,hi,he,hn,if_true,if_false,not_false_eq_true,
        and_self,Int.fract]
      ring
    rw [((hM.left_valid.mul hN).mul (right_valid M)).off he,(hM.mul hN).off he]
  rw [(hM.left_valid.mul hN).ungated hi,Matrix.mul_apply,Matrix.mul_apply]
  simp [left,hi]

def frac (v : Vec r) : Vec r := fun i => Int.fract (v i)

lemma frac_int (v : Vec r) : Nil.integral (v - frac v) := by
  intro i
  exact ⟨⌊v i⌋,by rw [Pi.sub_apply,frac,Int.fract,sub_sub_cancel]⟩

lemma left_bound (B : ShearHom r s) (v : Vec r) (i j : Letter r s) :
    |left (B.B (-frac v)) i j| ≤ 2 := by
  have hf (l : Fin r) : |(-frac v) l| ≤ 1 := by
    simp only [Pi.neg_apply,abs_neg,frac,abs_of_nonneg (Int.fract_nonneg (v l))]
    exact (Int.fract_lt_one _).le
  have hB : valid (B.B (-frac v)) := B.valid _
  by_cases he : i.edge j
  · by_cases hi : gate i
    · simp only [left,Matrix.of_apply,hi,he,if_true]
      split
      · norm_num
      rw [abs_of_nonneg (Int.fract_nonneg _)]
      exact (Int.fract_lt_one _).le.trans (by norm_num)
    rw [left,Matrix.of_apply,if_neg hi]
    cases i <;> cases j <;> simp only [Letter.edge,gate] at he hi <;> try contradiction
    · rw [B.x_base]; exact (hf _).trans (by norm_num)
    · rw [B.pair_base,abs_mul]
      exact (mul_le_one₀ (hf _) (abs_nonneg _) (hf _)).trans (by norm_num)
    rw [B.pair_x]
    refine (abs_add_le _ _).trans ?_
    rw [show (2:ℝ) = 1+1 by norm_num]
    apply add_le_add <;> split <;> first | exact hf _ | norm_num
  rw [hB.left_valid.off he]
  split <;> norm_num

#print axioms aligned
#print axioms left_bound
end Cyclic.Orders.NearFour.Align
end
