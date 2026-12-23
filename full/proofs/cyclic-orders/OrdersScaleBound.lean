import OrdersScaleWitness
import OrdersChartDyadic

/-! Select a sufficiently large working scale for the current
density without changing the input lattice coordinates. -/
noncomputable section
namespace Cyclic.Orders.Joint.Scale
open Finset
open Cube (pr)
open Sharp (eps)
open NearFour (Vec Lifts)
open NearFour.Metric (Close)
open NearFour.Slope (alt4 Quad)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r d n m : ℕ} {G V : Type} [AddCommGroup G] [AddCommGroup V] [Module ℝ V]
open NearFour.ShortGrid (Coeff)
open Rectify (Long Admissible)
open Chart (Data marked)
variable [NeZero p] {K C v : ℕ} {Z : ZMod p → Vec r}
  {π : Vec d →+ G} {f : ZMod p → ZMod p → G} {P : ZMod p × ZMod p → Prop}
  {F : ZMod p → Coeff r →+ G} {U : ZMod p → Coeff r → G}
  {L : ℝ} (A : Data n K C Z)
open Chart.Data (Size)
variable {a b : ℕ}

def enlargeCost (v n : ℕ) := 12*(v+1)+n+12
def enlarge (v n : ℕ) := 2^enlargeCost v n

omit [NeZero p] in
lemma adjust (hz : Lifts n Z) (v : ℕ) :
    2 ≤ enlarge v n ∧ 1000*r ≤ enlarge v n ∧ 2^(12*(v+1))+1 ≤ enlarge v n ∧
      2^n ≤ enlarge v n := by
  unfold enlarge enlargeCost
  have h : 2^(12*(v+1)) < 2^(12*(v+1)+n+12) := Nat.pow_lt_pow_right (by decide) (by omega)
  exact ⟨Nat.le_self_pow (by omega) _,Catalogue.large hz.size (by omega),h,
    Nat.pow_le_pow_right (by decide) (by omega)⟩

def overhead (v n m b : ℕ) :=
  n + enlargeCost v n*2*10 + (36*(v+1)+m+4+b)

lemma contract_bound (hr : r ≤ n) (v m b : ℕ) :
    (r:ℝ)*((((enlarge v n ^ 2)^10:ℕ):ℝ)*2^(36*(v+1)+m+4+b)) ≤ 2^overhead v n m b := by
  have h₁ := Size.num n (hr.trans Nat.lt_two_pow_self.le)
  have he := ((Size.integer (enlargeCost v n)).power 2).power 10
  have h₂ := h₁.mul (he.mul (Size.dy (36*(v+1)+m+4+b)))
  rw [overhead,add_assoc n]
  simp only [enlarge,Nat.cast_pow,Nat.cast_ofNat] at h₂ ⊢
  exact h₂.le

#print axioms contract_bound
end Cyclic.Orders.Joint.Scale
end
