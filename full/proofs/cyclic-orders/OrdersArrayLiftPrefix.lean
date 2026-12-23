import OrdersArrayLiftSwap

/-! An induction on the number of factors charges each
swap once. The cost of the correction uses the preceding
bound on letters strictly higher in the filtration. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
open Nil (axis cut)
variable {G : Model d} {b : Vec d} {R : ℝ}


lemma prefix_linear (hs : SignedAxes G) (hb : ∀ a, |b a| ≤ R) (hR : 0 ≤ R)
    (ih : PrefixBound G b R k) (c : Fin d) (hc : G.step < G.w c + (k+1))
    (t : ℝ) (n : ℕ) (hn : n ≤ d) (x : Vec d) :
    Within G (G.mul (cut b n) x) (G.mul (cut b n) (G.mul (axis c t) x))
      ((1 + n*R*(1+d*R)^k)*|t|) := by
  induction n generalizing x with
  | zero =>
    simpa only [Nil.cut_zero,G.zero_mul,Nat.cast_zero,zero_mul,add_zero,one_mul]
      using (Within.axis_step (G:=G) x c t)
  | succ n h =>
    let a : Fin d := ⟨n,hn⟩
    have hp := h (by omega) (G.mul (axis a (b a)) x)
    have hq := swap_increment hs hb hR ih a c hc t x
    rw [G.cut_succ b a,G.assoc,G.assoc]
    apply (hp.append hq).mono
    rw [Nat.cast_succ]
    exact le_of_eq (by ring)

lemma prefix_factor (hR : 0 ≤ R) (hn : n ≤ d) (k : ℕ) :
    1 + n*R*(1+d*R)^k ≤ (1+d*R)^(k+1) := by
  have h₁ : (1 : ℝ) ≤ 1+d*R := le_add_of_nonneg_right (by positivity)
  have h₂ : (n:ℝ) ≤ d := by exact_mod_cast hn
  calc
    _ ≤ (1+d*R)^k + d*R*(1+d*R)^k :=
      add_le_add (one_le_pow₀ h₁)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hR)
          (by positivity))
    _ = _ := by rw [pow_succ]; ring

#print axioms prefix_linear
#print axioms prefix_factor

end Cyclic.Orders.Joint.ArrayLift
end
