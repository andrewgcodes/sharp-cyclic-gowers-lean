import OrdersContrastChoose

/-! Contract a scaled error at every actual fine vector.
The projection is taken after evaluating the full additive
coefficient. -/
noncomputable section
namespace Cyclic.Orders.Joint.Scale
open Finset
open Cube (pr)
open Sharp (eps)
open NearFour (Vec Lifts Freiman)
open NearFour.Slope (alt4 Quad)
open NearFour.Metric (Close)
open NearFour.ShortGrid (Coeff)
open Rectify (Long)
open Chart (Data marked)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r d n m v b K C : ℕ} [NeZero p]
    {V E G : Type} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup E] [AddCommGroup G]
    {π : E →+ G} {R L : ℝ} {P : ZMod p × ZMod p → Prop}
    {Z : ZMod p → Vec r}


variable {π₀ : Vec d →+ G} {F : ZMod p → Coeff r →+ G}

theorem contract_quad (A : Data n K C Z) (hK : 2 ≤ K) (hC : K^7 ≤ C)
    {q : ℕ} {u : ZMod p × ZMod p × ZMod p}
    (he : Close (bundle π₀ A.weight) (2^v) (alt4 (fun s => q • A.pack (F s)) u))
    (t : ZMod p) (hb : (r:ℝ)*((((K^2)^10:ℕ):ℝ)*2^v) ≤ 2^b) :
    Close π₀ (2^b) (q • alt4 F u (A.fine t)) := by
  have h := apply_close (A.weight_pos hK hC) (by positivity) (B:=(K^2)^10)
    (x:=A.fine t) (A.parts.small t) he
  simp only [Fintype.card_fin,alt4,map_sub,map_add,map_nsmul,A.pack_apply,
    AddMonoidHom.sub_apply,AddMonoidHom.add_apply,smul_sub,smul_add] at h ⊢
  exact h.mono hb

def testCost (n N v : ℕ) := n + N*2*10 + v

lemma evaluation_cost (hr : r ≤ n) (N v : ℕ) :
    (r:ℝ)*((((((2^N)^2)^10):ℕ):ℝ)*2^v) ≤ 2^testCost n N v := by
  have h₁ := Chart.Data.Size.num n (hr.trans Nat.lt_two_pow_self.le)
  have he := ((Chart.Data.Size.integer N).power 2).power 10
  have h₂ := h₁.mul (he.mul (Chart.Data.Size.dy v))
  rw [testCost,add_assoc n]
  simp only [Nat.cast_pow,Nat.cast_ofNat] at h₂ ⊢
  exact h₂.le

#print axioms contract_quad
#print axioms evaluation_cost
end Cyclic.Orders.Joint.Scale
end
