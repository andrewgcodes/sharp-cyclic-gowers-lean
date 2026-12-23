import OrdersNetworkExactFourTree
import OrdersNetworkNearFourPower

/-! Dyadic balanced walks. The first leaf is positive, and the remaining
noise contains exactly one fewer positive summand. -/

noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Balls
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {ω G : Type} [AddCommGroup G] {k r n N : ℕ}
namespace Retain

variable [Fintype ω] [Fintype G] (μ : Law ω) (X : ω → G)

def full (k : ℕ) : Law G := (powerLaw μ k).map (walk X k)

def rest : ℕ → Law G
  | 0 => Law.pure 0
  | k+1 => (rest k).dif (full μ X k)

lemma full_succ (k : ℕ) : full μ X (k+1) = (full μ X k).dif (full μ X k) := by
  apply Law.avg_ext
  intro f
  simp only [full,power_succ,walk_succ,Law.avg_map,Law.avg_prod,Law.avg_dif,diff]

lemma opp_full (k : ℕ) : (full μ X (k+1)).opp = full μ X (k+1) := by
  rw [full_succ,Law.opp_dif]

lemma first_walk (k : ℕ) (f : ω → G → ℝ) :
    (powerLaw μ k).avg (fun w => f (first k w) (walk X k w)) =
      μ.avg (fun x => (rest μ X k).avg (fun y => f x (X x+y))) := by
  induction k generalizing f with
  | zero => simp only [rest,Law.avg_pure,add_zero];rfl
  | succ k ih =>
    rw [power_succ,Law.avg_prod,rest]
    simp only [Law.avg_dif,full,Law.avg_map,← add_sub_assoc]
    exact ih (fun x y => (powerLaw μ k).avg (fun w => f x (y - walk X k w)))

lemma first_law (k : ℕ) : (powerLaw μ k).map (first k) = μ := by
  apply Law.avg_ext
  intro f
  rw [Law.avg_map]
  simpa only [Law.avg_const] using first_walk μ (fun _ => (0:ZMod 1)) k (fun i _ => f i)

lemma full_rest (k : ℕ) : full μ X k = (rest μ X k).conv (μ.map X) := by
  apply Law.avg_ext
  intro f
  rw [Law.conv_comm,Law.avg_conv,Law.avg_map,full,Law.avg_map]
  exact first_walk μ X k (fun _ y => f y)

lemma first_ent (k : ℕ) :
    (powerLaw μ k).ent (fun w => (first k w,walk X k w)) = μ.H + (rest μ X k).H := by
  let g : ω × G → ω × G := fun z => (z.1,X z.1+z.2)
  have hg : Function.Injective g := by
    rintro ⟨x,y⟩ ⟨a,b⟩ h
    obtain ⟨rfl,h'⟩ := Prod.mk.inj h
    exact Prod.ext rfl (add_left_cancel h')
  have hh : (powerLaw μ k).map (fun w => (first k w,walk X k w)) =
      (μ.prod (rest μ X k)).map g := by
    apply Law.avg_ext
    intro f
    rw [Law.avg_map,Law.avg_map,Law.avg_prod]
    exact first_walk μ X k (fun i y => f (i,y))
  rw [Law.ent,hh,Law.H_map_inj _ _ hg,Law.prod_H]

lemma pair_power (k : ℕ) : full μ X (k+1) =
    convPow ((μ.map X).opp.conv (μ.map X)) (2^k) := by
  induction k with
  | zero => rw [full_succ,pow_zero,convPow_one,Law.conv_comm];rfl
  | succ k ih =>
    rw [full_succ,Law.dif,opp_full,ih,pow_succ,mul_two,convPow_add]

lemma rest_power (k : ℕ) : rest μ X (k+1) =
    (convPow (μ.map X).opp (2^k)).conv (convPow (μ.map X) (2^k-1)) := by
  induction k with
  | zero =>
    rw [rest,rest,Law.dif,zero_conv,pow_zero,convPow_one,Nat.sub_self,convPow_zero,conv_zero];rfl
  | succ k ih =>
    rw [rest,Law.dif,opp_full,ih,pair_power,convPow_conv,conv_cross,← convPow_add,← convPow_add]
    rw [pow_succ,mul_two,show 2^k-1+2^k=2^k+2^k-1 by have := Nat.one_le_two_pow (n:=k); omega]

#print axioms first_ent
#print axioms rest_power
end Retain
end Cyclic.Orders.NearFour.Exact
end
