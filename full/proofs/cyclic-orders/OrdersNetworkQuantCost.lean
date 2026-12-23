import OrdersNetworkQuantFibre

noncomputable section
namespace Cyclic.Orders.Nil.Quant
open Finset Bin
open scoped Classical BigOperators Matrix
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

variable {M : ℝ}

def unitExponent (k : ℕ) := k + 3 * rawExp k + 1

lemma unit_le (hm : 8 ≤ M) (hd : (d:ℝ)+1 ≤ M) :
    unitCost G M ≤ M^(unitExponent G.step) := by
  have hp : 1 ≤ M := by linarith
  have hn := zero_le_one.trans hp
  have ht : 2*((d:ℝ)+1)*M ≤ M^3 := by
    calc 2*((d:ℝ)+1)*M ≤ M*M*M := by gcongr; linarith
         _ = M^3 := by ring
  let P := M^(G.step + 3 * rawExp G.step)
  have hP : M ≤ P := le_self_pow₀ hp (by have := rawExp_pos G.step;omega)
  have hq : ((d:ℝ)+1)^G.step * (2*((d:ℝ)+1)*M)^(rawExp G.step) ≤ P := by
    unfold P
    rw [pow_add,pow_mul]
    gcongr
  unfold unitCost unitExponent
  rw [pow_succ]
  change _ ≤ P * M
  calc _ ≤ P * 3 := by linarith only [hP,hq,hp]
       _ ≤ P * M := mul_le_mul_of_nonneg_left (by linarith) (hn.trans hP)

def finalExponent (r : ℕ) := 1 + (r+1+1 + (1+(r+2)) * (r+1)) + (1+(r+1+2))

lemma cost_le (hm : 8 ≤ M) (hd : (d:ℝ)+2 ≤ M) :
    cost G M ≤ M^(finalExponent G.step) := by
  have hp : 0 ≤ M := by linarith
  have h₂ : 2 ≤ M := by linarith
  have hd' : ((d+1:ℕ):ℝ)+1 ≤ M := by push_cast; linarith
  change 8 * ((((d+1:ℕ):ℝ)+1)^(G.step+1) * (((d+1:ℕ):ℝ)+1) *
    (2*M^(G.step+2))^(G.step+1)) * (M * M^(G.step+1+2)) ≤ _
  calc _ ≤ M * (M^(G.step+1) * M * (M * M^(G.step+2))^(G.step+1)) *
        (M * M^(G.step+1+2)) := by gcongr
       _ = M^(finalExponent G.step) := by
        unfold finalExponent
        rw [pow_add M (1+_),pow_add M 1,pow_add M (G.step+1+1),
          pow_add M (G.step+1) 1,pow_mul M (1+_),pow_add M 1,pow_add M 1,pow_one]
        rfl

variable {B a b : ℕ}

def cap (B a : ℕ) : ℝ := 2^(B^a)

lemma cap_mono (hB : 2 ≤ B) (h : a ≤ b) : cap B a ≤ cap B b :=
  pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by omega) h)

lemma absorb (hB : 2 ≤ B) (a b : ℕ) : (cap B a)^b ≤ cap B (a+b) := by
  unfold cap
  rw [← pow_mul,pow_add B]
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _
    ((Nat.lt_two_pow_self (n:=b)).le.trans (Nat.pow_le_pow_left hB b)))

lemma cap_eight (hB : 2 ≤ B) : 8 ≤ cap B 2 := by
  have h₁ : (8:ℝ) ≤ 2^(2^2:ℕ) := by norm_num
  exact h₁.trans (pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left hB _))

lemma cap_basic (hB : 2 ≤ B) (hd : d ≤ B) : (d:ℝ)+2 ≤ cap B 2 := by
  have hh : d+2 ≤ B^2 := by nlinarith
  unfold cap
  exact_mod_cast (hh.trans (Nat.lt_two_pow_self (n:= B^2)).le)

lemma dim_clock (hB : 2 ≤ B) (hd : d ≤ B) : dim (clock G) ≤ B^(2*(G.step+1)+1) := by
  have hh : d+1+1 ≤ B^2 := by nlinarith
  have hg : (d+1+1)^((clock G).step) ≤ B^(2*(G.step+1)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hh (G.step+1)
  have hg' : d+1 ≤ B^(2*(G.step+1)) :=
    (Nat.le_succ _).trans ((Nat.le_self_pow (by change G.step+1 ≠ 0;omega) _).trans hg)
  apply (dim_le (clock G)).trans
  rw [pow_succ]
  exact (Nat.add_le_add hg' hg).trans (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ hB)

#print axioms cost_le
#print axioms dim_clock

end Cyclic.Orders.Nil.Quant
end
