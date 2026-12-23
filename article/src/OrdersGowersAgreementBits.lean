import OrdersGowersAgreementDefs
import OrdersMomentsRates

/-! Constants for derivative pruning and for sampling. The retained
cube mass depends on the initial scale n alone, while the costs of
sampling are set only after the requested precision L is given. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Start
open Sharp
set_option autoImplicit false

def baseBits (n : ℕ) := (n+1)*2+1
def massBits (k n : ℕ) := baseBits n * 2^k
def badBits (k n : ℕ) := massBits k n + k + 1
def linkBits (k n : ℕ) := baseBits n + badBits k n
def errBits (k L : ℕ) := L+k+2
def sampleBits (k n L : ℕ) := linkBits k n + errBits k L + 2
def countBits (k m r : ℕ) := k+(r+(r+(r+(m+m))))

lemma eps_add (a b : ℕ) : eps (a+b) = eps a * eps b := by
  rw [eps,eps,eps,pow_add,div_mul_div_comm,one_mul]

lemma base_eq (n : ℕ) : 2 * eps (baseBits n) = eps (n+1)^2 := by
  rw [baseBits,eps_add,eps_pow,show eps 1 = 1/2 by norm_num [eps]]
  ring

lemma link_le (k n : ℕ) :
    eps (linkBits k n) ≤ eps (massBits k n) - 2^k * eps (badBits k n) := by
  have he : (2:ℝ)^k * eps (badBits k n) = eps (massBits k n + 1) := by
    rw [badBits,show massBits k n + k + 1 = massBits k n + 1 + k by omega,eps_add]
    unfold eps
    field_simp
  rw [he]
  apply le_trans (eps_le (show massBits k n + 1 ≤ linkBits k n by
    unfold linkBits badBits; omega))
  rw [eps_add,show eps 1 = 1/2 by norm_num [eps]]
  linarith

lemma error_le (k L : ℕ) :
    (2^k*eps (errBits k L) + eps (errBits k L)) + 2^k*eps (errBits k L) ≤ eps L := by
  have he : (2:ℝ)^k * eps (errBits k L) = eps (L+2) := by
    rw [errBits,show L+k+2 = L+2+k by omega,eps_add]
    unfold eps
    field_simp
  rw [he]
  have hl := eps_le (show L+2 ≤ errBits k L by unfold errBits; omega)
  rw [eps_add,show eps 2 = 1/4 by norm_num [eps]] at hl ⊢
  linarith [eps_pos L]

lemma cost_le (k n L : ℕ) :
    Cube.shiftCost (eps (linkBits k n)) (eps (errBits k L)) ≤ 2^sampleBits k n L := by
  unfold Cube.shiftCost eps sampleBits
  rw [one_div_one_div,div_div_eq_mul_div,div_one,pow_add,pow_add]
  linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=linkBits k n + errBits k L) |>.trans_eq (pow_add _ _ _)]

lemma rates (d c : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n L : ℕ, 2 ≤ n → n ≤ L →
      massBits (d+1) n ≤ C*n ∧
      countBits (d+1) (c*((n+1)*2^d)) (sampleBits (d+1) n L) ≤ L^C ∧
      ((n+1)*2^d)^c + ((n+1)*2^d)^c ≤ L^C := by
  let k := d+1
  have hb : MSize.Poly baseBits :=
    ((MSize.linear.add (MSize.const 1)).mul (MSize.const 2)).add (MSize.const 1)
  have hbad : MSize.Poly (badBits k) :=
    (((hb.mul (MSize.const (2^k))).add (MSize.const k)).add (MSize.const 1))
  have hr : MSize.Poly (fun L => sampleBits k L L) :=
    ((hb.add hbad).add ((MSize.linear.add (MSize.const k)).add (MSize.const 2))).add (MSize.const 2)
  have hx := (MSize.linear.add (MSize.const 1)).mul (MSize.const (2^d))
  have hm := (MSize.const c).mul hx
  have hj := (MSize.const k).add (hr.add (hr.add (hr.add (hm.add hm))))
  obtain ⟨e,he⟩ := hj.add ((hx.pow c).add (hx.pow c))
  let C := 4 * 2^k + e
  refine ⟨C,by unfold C; exact (show 1 ≤ 4*2^k from Nat.succ_le_of_lt (by positivity)).trans (Nat.le_add_right _ _),?_⟩
  intro n L hn hl
  have hmass : massBits k n ≤ C*n := by
    unfold massBits
    calc
      _ ≤ (4*n)*2^k := Nat.mul_le_mul_right _ (by unfold baseBits; omega)
      _ = 4*2^k*n := by ring
      _ ≤ C*n := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have htotal : countBits k (c*((L+1)*2^d)) (sampleBits k L L) +
      (((L+1)*2^d)^c + ((L+1)*2^d)^c) ≤ L^C :=
    (he L (by omega)).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _))
  refine ⟨hmass,le_trans ?_ ((Nat.le_add_right _ _).trans htotal),
    le_trans ?_ ((Nat.le_add_left _ _).trans htotal)⟩
  · change countBits k _ _ ≤ _
    unfold countBits sampleBits linkBits badBits massBits baseBits
    gcongr
  · gcongr

#print axioms rates
end Cyclic.Orders.Agreement.Start
end
