import U3NetworkLaws

/-! The variational objective cannot increase on adjoining an independent
copy of a minimizing pair. We use dyadic blocks of four doublings. -/

noncomputable section
open Finset
open scoped Classical Pointwise ComplexConjugate
namespace Cyclic.U3Network
open Cube (len)
set_option autoImplicit false

variable {G : Type} [Fintype G] [AddCommGroup G] {A : Finset G} {X Y : Law G}
variable {a n l k : ℕ}

def copies (X : Law G) : ℕ → Law G
  | 0 => Law.pure 0
  | m+1 => (copies X m).conv X

lemma copies_zero (X P : Law G) : (copies X 0).conv P = P := by
  apply Law.avg_ext
  intro f
  simp [copies]

lemma copies_one (X : Law G) : copies X 1 = X := copies_zero X X

lemma copies_add (X : Law G) (n m : ℕ) : copies X (n+m) = (copies X n).conv (copies X m) := by
  induction m with
  | zero => rw [add_zero,Law.conv_comm,copies_zero]
  | succ m ih =>
    rw [← add_assoc,copies,ih,Law.conv_assoc]
    rfl

lemma copies_left (X : Law G) (n : ℕ) : copies X (n+1) = X.conv (copies X n) := by
  rw [copies,Law.conv_comm]

lemma copies_mono (X : Law G) : Monotone (fun n => (copies X n).H) := by
  apply monotone_nat_of_le_succ
  intro n
  exact sub_nonneg.mp ((copies X n).cost_nonneg X)

lemma opp_rd (P Q : Law G) : P.opp.rd Q.opp = P.rd Q := by
  have e : P.opp.dif Q.opp = (P.dif Q).opp := by
    rw [Law.dif,Law.dif,Law.opp_conv]
  rw [Law.rd,e,Law.H_opp,Law.H_opp,Law.H_opp]
  rfl

lemma link_sum (P Q : Law G) : P.link Q.opp = (P.conv Q).opp := by
  rw [Law.link_as,Law.dif,Law.opp_conv,Law.conv_comm]

lemma avg_score (P Q R S : Law G) :
    (P.link Q).avg (fun z => (R.link S).avg
      (fun w => score (P.posterior Q z,R.posterior S w))) +
        score (P.link Q,R.link S) ≤ score (P,R) + score (Q,S) := by
  have h := P.fibre_distance Q R S
  have h₁ := P.posterior_entropy Q
  have h₂ := R.posterior_entropy S
  have h₃ : (P.link Q).H = (P.dif Q).H := by rw [Law.link_as,Law.dif_H]
  have h₄ : (R.link S).H = (R.dif S).H := by rw [Law.link_as,Law.dif_H]
  simp only [score,Law.avg_sub,Law.avg_add,Law.avg_const,Law.avg_smul]
  linarith only [h,h₁,h₂,h₃,h₄]

lemma Minimal.step (h : Minimal A X Y) (P Q : Law G) :
    score (X.conv P,Y.conv Q) ≤ score (P,Q) := by
  have hl : score (X,Y) ≤ (X.link P.opp).avg (fun z => (Y.link Q.opp).avg
      (fun w => score (X.posterior P.opp z,Y.posterior Q.opp w))) := by
    apply Law.le_avg
    intro z hz
    apply Law.le_avg
    intro w hw
    exact h.2.2 _ _ (h.1.posterior hz) (h.2.1.posterior hw)
  have ht := (add_le_add_left hl _).trans (avg_score X P.opp Y Q.opp)
  rw [link_sum,link_sum] at ht
  simp only [score,opp_rd,Law.H_opp] at ht
  exact le_of_add_le_add_left ht

lemma Minimal.copies_score (h : Minimal A X Y) (hn : 1 ≤ n) :
    score (copies X n,copies Y n) ≤ score (X,Y) := by
  induction n,hn using Nat.le_induction with
  | base => rw [copies_one,copies_one]
  | succ n _ ih => rw [copies_left,copies_left]; exact (h.step _ _).trans ih

lemma double_self (X : Law G) : X.cost X ≤ 2 * X.rd X := by
  have e := X.opp.diminish X X
  have g := (X.conv X).cost_nonneg X.opp
  rw [Law.rd_self,Law.dif,Law.conv_comm X X.opp]
  unfold Law.cost at *
  rw [Law.H_opp,Law.conv_assoc] at e
  rw [Law.conv_comm (X.conv X)] at g
  linarith

def budget (X Y : Law G) (n : ℕ) :=
  1000 * X.rd Y + ((copies X n).H + (copies Y n).H - (X.H + Y.H))

lemma budget_one (X Y : Law G) : budget X Y 1 = 1000 * X.rd Y := by
  simp [budget,copies_one]

lemma budget_mono (X Y : Law G) : Monotone (budget X Y) :=
  fun _ _ h => add_le_add le_rfl (sub_le_sub
    (add_le_add (copies_mono X h) (copies_mono Y h)) le_rfl)

lemma budget_nonneg (X Y : Law G) (hn : 1 ≤ n) : 0 ≤ budget X Y n := by
  apply le_trans _ (budget_mono X Y hn)
  rw [budget_one]
  exact mul_nonneg (by norm_num) (X.rd_nonneg Y)

lemma gap_le (X Y : Law G) (hn : 1 ≤ n) : (copies X n).H - X.H ≤ budget X Y n := by
  have h := copies_mono Y hn
  dsimp only at h
  rw [copies_one] at h
  unfold budget
  linarith [X.rd_nonneg Y]

lemma Minimal.double (h : Minimal A X Y) (hn : 1 ≤ n) :
    budget X Y (2*n) ≤ (126/125) * budget X Y n := by
  have hs := h.copies_score hn
  let P := copies X n
  let Q := copies Y n
  have hx : P.cost P ≤ 4 * P.rd Q := by
    have h₁ := P.rd_triangle Q P
    rw [Law.rd_swap Q P] at h₁
    linarith only [h₁,double_self P]
  have hy : Q.cost Q ≤ 4 * P.rd Q := by
    have h₁ := Q.rd_triangle P Q
    rw [Law.rd_swap Q P] at h₁
    linarith only [h₁,double_self Q]
  rw [two_mul]
  simp only [budget,copies_add]
  simp only [P,Q,Law.cost] at hx hy
  unfold score at hs
  linarith only [hx,hy,hs]

lemma Minimal.block (h : Minimal A X Y) (hn : 1 ≤ n) :
    budget X Y (16*n) ≤ 2 * budget X Y n := by
  have h₁ := h.double hn
  have h₂ := h.double (n := 2*n) (by omega)
  have h₃ := h.double (n := 2*(2*n)) (by omega)
  have h₄ := h.double (n := 2*(2*(2*n))) (by omega)
  rw [show 16*n = 2*(2*(2*(2*n))) by ring]
  linarith only [h₁,h₂,h₃,h₄,budget_nonneg X Y hn]

theorem Minimal.dyadic (h : Minimal A X Y) (k : ℕ) :
    budget X Y (16^k) ≤ 2^k * (1000 * X.rd Y) := by
  induction k with
  | zero => rw [pow_zero,pow_zero,one_mul,budget_one]
  | succ k ih =>
    rw [pow_succ',pow_succ' (2:ℝ),mul_assoc]
    exact (h.block (one_le_pow₀ (by decide))).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

#print axioms Minimal.dyadic

end Cyclic.U3Network
end
