import OrdersNetworkQuantGroup
import OrdersQuantDefs

noncomputable section
namespace Cyclic.Orders.Nil.Quant
open Finset Bin
open scoped Classical BigOperators Matrix
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

open Cyclic.Sharp.Balance (Word)

def join (t : ℝ) (x : Vec d) : Vec (d+1) := Fin.cons t x
def tail (x : Vec (d+1)) : Vec d := fun i => x i.succ

@[simp] lemma join_zero (t) (x : Vec d) : join t x 0 = t := Fin.cons_zero _ _
@[simp] lemma join_succ (t) (x : Vec d) (i) : join t x i.succ = x i := Fin.cons_succ _ _ _
@[simp] lemma tail_join (t) (x : Vec d) : tail (join t x) = x := funext (join_succ t x)
@[simp] lemma join_tail (x : Vec (d+1)) : join (x 0) (tail x) = x := by
  funext i; cases i using Fin.cases <;> simp [tail]

def clockWeight : Fin (d+1) → ℕ := Fin.cons 1 G.w
def clockMul (x y : Vec (d+1)) := join (x 0 + y 0) (G.mul (tail x) (tail y))

lemma clockLaw (i) : Cross (clockWeight G) (clockWeight G i)
    (fun x y => clockMul G x y i - (x i + y i)) := by
  cases i using Fin.cases with
  | zero => simp only [clockMul,join_zero,sub_self]; exact .zero
  | succ i =>
    have h₁ : G.WMap (clockWeight G) (fun x _ => tail x) := by
      intro j; simpa [clockWeight,tail] using Word.fst (w:=clockWeight G) j.succ
    have h₂ : G.WMap (clockWeight G) (fun _ y => tail y) := by
      intro j; simpa [clockWeight,tail] using Word.snd (w:=clockWeight G) j.succ
    have h := (h₁.prod h₂ i).mixed
    simp only [show tail (0 : Vec (d+1)) = 0 from rfl,G.mul_zero,G.zero_mul,
      Pi.zero_apply,add_zero] at h
    simpa [clockMul,clockWeight,tail] using h

lemma integral_join {t : ℝ} {x : Vec d} (ht : ∃ n : ℤ, t = n) (hx : integral x) :
    integral (join t x) := by
  intro i
  cases i using Fin.cases with
  | zero => rw [join_zero]; exact ht
  | succ j => rw [join_succ]; exact hx j

def clock : Model (d+1) where
  step := G.step+1
  w := clockWeight G
  positive i := by
    cases i using Fin.cases with
    | zero => simp [clockWeight]
    | succ j => simpa [clockWeight] using G.positive j
  degree i := by
    cases i using Fin.cases with
    | zero => simp [clockWeight]
    | succ j => simpa [clockWeight] using (G.degree j).trans (Nat.le_succ _)
  sorted := by
    intro i j h
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [clockWeight] at h ⊢
    · exact G.positive _
    · exact G.sorted h
  mul := clockMul G
  assoc x y z := by simp [clockMul,add_assoc,G.assoc]
  ordered x y h := by
    have ht := G.ordered (tail x) (tail y) (fun i j hi hj =>
      Fin.succ_le_succ_iff.mp (h i.succ j.succ hi hj))
    funext i
    cases i using Fin.cases <;> simp only [clockMul,ht,join_zero,join_succ,Pi.add_apply,tail]
  law := clockLaw G
  mul_integral := by
    intro x y hx hy
    obtain ⟨m,hm⟩ := hx 0
    obtain ⟨n,hn⟩ := hy 0
    exact integral_join ⟨m+n,by simp [hm,hn]⟩
      (G.mul_integral (fun j => hx j.succ) (fun j => hy j.succ))

lemma clock_mul (x y) : (clock G).mul x y = join (x 0 + y 0) (G.mul (tail x) (tail y)) := rfl

lemma clock_inv (x) : (clock G).inv x = join (-x 0) (G.inv (tail x)) := by
  apply Model.inv_unique
  rw [clock_mul,tail_join,join_zero,G.mul_inv,add_neg_cancel]
  exact join_tail (0 : Vec (d+1))

lemma norm_join {R t : ℝ} {x : Vec d} (hR : 0 ≤ R) (ht : |t| ≤ R) (hx : ‖x‖ ≤ R) :
    ‖join t x‖ ≤ R := by
  apply (pi_norm_le_iff_of_nonneg hR).mpr
  intro i
  cases i using Fin.cases with
  | zero => rw [join_zero]; exact ht
  | succ j => rw [join_succ]; exact (norm_le_pi_norm _ _).trans hx

lemma norm_tail (x : Vec (d+1)) : ‖tail x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun i => norm_le_pi_norm x i.succ)

lemma clock_equiv {x y} : (clock G).EquivMod x y ↔
    (∃ n : ℤ, -x 0 + y 0 = (n:ℝ)) ∧ G.EquivMod (tail x) (tail y) := by
  rw [Model.EquivMod,clock_inv,clock_mul,join_zero,tail_join]
  constructor
  · intro h
    exact ⟨by simpa only [join_zero] using h 0,fun i => by
      simpa only [join_succ] using h i.succ⟩
  · exact fun h => integral_join h.1 h.2

#print axioms clock
#print axioms clock_equiv

end Cyclic.Orders.Nil.Quant
end
