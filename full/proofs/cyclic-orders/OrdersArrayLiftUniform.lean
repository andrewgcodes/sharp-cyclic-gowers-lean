import OrdersArrayLiftSiteRate

/-! Use the larger of the two rates for both distances.
The radius is exponential in the bit scale, but no factor
for the cardinality of the array occurs. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
variable {G : Model d} {K : ℝ} {X : ℤ × Sample m → Vec d}


def Uniform {e : ℕ} (G : Model d) (H : Model e) (X : ℤ × Sample m → Vec d)
    (g : ℤ → Vec e) (n B : ℕ) : Prop :=
  ∀ z : Sample m, Nil.integral z → (∀ a, |z a| ≤ (2:ℝ)^n) → ∀ x y : ℤ,
    G.wordDist (X (x,z)) (X (y,z)) ≤ (2:ℝ)^(B*n) * H.wordDist (g x) (g y) ∧
    G.dist (X (x,z)) (X (y,z)) ≤ (2:ℝ)^(B*n) * H.dist (g x) (g y)

theorem uniform_of_controls {H : Model (dim G m)} {g : ℤ → Vec (dim G m)}
    (h : profile G.w G.step A n) (hk : 1 ≤ G.step) (hn : 1 ≤ n) (hm : m ≤ A*n)
    (hc : Controls G H X g ((2:ℝ)^n) (siteCost d m G.step ((2:ℝ)^n))) :
    Uniform G H X g n (chainRate G.step A) := by
  intro z hz hb x y
  obtain ⟨hw,hd⟩ := hc z hz hb x y
  have hs := (bound_siteCost hn hm (h.size hk)).2
  have hn' : siteRate G.step A*n ≤ chainRate G.step A*n :=
    Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  have hp : 0 ≤ H.wordDist (g x) (g y) :=
    (H.dist_nonneg _ _).trans (H.compare_word _ _).1
  refine ⟨hw.trans (mul_le_mul_of_nonneg_right
    (hs.trans (pow_le_pow_right₀ (by norm_num) hn')) hp),?_⟩
  rw [← mul_assoc] at hd
  exact hd.trans (mul_le_mul_of_nonneg_right (bound_chainCost h hk hn hm).2
    (H.dist_nonneg _ _))

#print axioms uniform_of_controls

end Cyclic.Orders.Joint.ArrayLift
end
