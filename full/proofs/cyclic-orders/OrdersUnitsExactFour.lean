import OrdersUnitsExactFourRound

/-! At n=t^8, the grid has side 2^(t^10). The long-direction
count uses only the bit length of the defining integral equations
in addition to the rank of the grid. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Module
set_option autoImplicit false

namespace KernelGrid
variable {A S u r t : ℕ}

def budget (A S : ℕ) := (A+2)*A + 2*A + 12 + S

lemma count_rate (ht : 2 ≤ t) (hr : r ≤ A*t^10)
    (hu : t^10*u ≤ (A*t^8+2)*r) : u ≤ budget A S*t^8 := by
  have hp : 1 ≤ t^8 := Nat.one_le_pow _ _ (by omega)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < t^10 by positivity)
  calc
    _ ≤ (A*t^8+2)*r := hu
    _ ≤ ((A+2)*t^8)*(A*t^10) := Nat.mul_le_mul (by rw [add_mul];omega) hr
    _ = t^10*(((A+2)*A)*t^8) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by unfold budget; omega))

lemma size_rate (ht : 2 ≤ t) (hr : r ≤ A*t^10) : (r:ℝ) ≤ (2:ℝ)^((A+10)*t^8) := by
  have h₁ : 1 ≤ t^8 := Nat.one_le_pow _ _ (by omega)
  have h₂ : t ≤ t^8 := Nat.le_self_pow (by decide) t
  suffices h : r ≤ 2^((A+10)*t^8) by exact_mod_cast h
  refine hr.trans ?_
  rw [add_mul,pow_add,Nat.mul_comm 10,pow_mul _ (t^8) 10]
  exact Nat.mul_le_mul ((Nat.lt_two_pow_self (n:=A)).le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ h₁)))
    (Nat.pow_le_pow_left (h₂.trans Nat.lt_two_pow_self.le) _)

lemma operator_rate (ht : 2 ≤ t) (hr : r ≤ A*t^10) :
    1 + r * (2:ℝ)^(A*t^8) ≤ 2^(budget A S*t^8) := by
  have hp : 1 ≤ t^8 := Nat.one_le_pow _ _ (by omega)
  let m := (A+10)*t^8 + A*t^8
  have he : (r:ℝ) * (2:ℝ)^(A*t^8) ≤ (2:ℝ)^m := by
    rw [show m = _ + _ from rfl,pow_add]
    exact mul_le_mul_of_nonneg_right (size_rate ht hr) (by positivity)
  refine (add_le_add (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=m)) he).trans ?_
  rw [← mul_two,← pow_succ]
  apply pow_le_pow_right₀ (by norm_num)
  have h : 2*A+11 ≤ budget A S := by unfold budget; omega
  apply le_trans _ (Nat.mul_le_mul_right (t^8) h)
  unfold m
  rw [add_mul,add_mul,mul_assoc 2]
  omega

lemma rounding_rate (ht : 2 ≤ t) (hr : r ≤ A*t^10) :
    (r:ℝ) * ((2:ℝ)^(S*t^8) * 2^(t^10)) ≤ 2^(budget A S*t^10) := by
  refine (mul_le_mul_of_nonneg_right (size_rate ht hr) (by positivity)).trans ?_
  rw [← pow_add,← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have hp : t^8 ≤ t^10 := Nat.pow_le_pow_right (by omega) (by decide)
  calc
    _ = (A+10+S)*t^8 + t^10 := by ring
    _ ≤ (A+10+S)*t^10 + t^10 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hp) _
    _ = (A+10+S+1)*t^10 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by unfold budget;omega)

end KernelGrid

open KernelGrid

theorem projectionCut_of_seysen (hs : Seysen) : ProjectionCut := by
  intro A hA
  obtain ⟨S,_,basis⟩ := hs A hA
  refine ⟨budget A S,by unfold budget;omega,?_⟩
  intro t ht r h hr hh B hi hb
  let d := finrank ℝ B.ker
  have hd : d ≤ r := B.ker.finrank_le.trans_eq (finrank_fin_fun ℝ)
  have hsize : d ≤ A*t^16 := hd.trans (hr.trans (Nat.mul_le_mul_left A
    (Nat.pow_le_pow_right (by omega) (by decide))))
  have hspan := span_eq B hi
  obtain ⟨β,v,hβ,hv,he,_,hk,hδ⟩ := basis t ht hsize (lattice B) (finite_ball B) (by rw [hspan])
  let T : System B d ((2:ℝ)^(S*t^8)) := ⟨rfl,β,v,hβ,hv,
    fun x hx => he x (by rw [hspan];exact hx),hk,hδ⟩
  obtain ⟨u,hu,b,hb₁,hb₂,hb₃⟩ := T.cut (by positivity) (t^10) (A*t^8) hi hb
  refine ⟨u,count_rate ht hr hu,b,hb₁,?_,?_⟩
  · intro x
    exact (hb₂ x).trans (mul_le_mul_of_nonneg_right (operator_rate ht hh) (norm_nonneg x))
  intro x hx hx'
  obtain ⟨z,hz,hz',hz'',hbound⟩ := hb₃ x hx hx'
  exact ⟨z,hz,hz',hz'',hbound.trans (rounding_rate ht (hd.trans hr))⟩

#print axioms projectionCut_of_seysen
end Cyclic.Orders.NearFour.Exact
end
