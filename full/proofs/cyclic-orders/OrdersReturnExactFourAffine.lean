import OrdersReturnExactFourNet

/-! Localize the observations and the visible lift on a common cell.
The affine intercept can be arbitrarily large. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Sharp
open Cube (pr pr_mono)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
namespace RowProof
variable {n m d L l t A p r : ℕ} {X I V : Type}


variable [Fintype X] [Nonempty X] [Fintype I]
theorem affine_cell (f : X → I → ℝ) (E : X → Prop) (h : eps n ≤ pr E)
    (hb : ∀ x, E x → ∀ i, |f x i| ≤ (2:ℝ)^m)
    (hf : ∃ s ≤ d, ∃ U : Vec s →ₗ[ℝ] (I → ℝ), ∃ c : I → ℝ, ∀ x, E x → ∃ z, f x = c + U z)
    (l : ℕ) :
    ∃ S : X → Prop, (∀ x, S x → E x) ∧ eps (n+3*d*(m+l+2)) ≤ pr S ∧
      ∀ x, S x → ∀ y, S y → ∀ i, |f x i - f y i| ≤ eps l := by
  obtain ⟨s,hs,U,c,hf⟩ := hf
  obtain ⟨x₀,h₀⟩ := Cube.pr_exists ((eps_pos _).trans_le h)
  obtain ⟨z₀,hz₀⟩ := hf _ h₀
  let W := U.range
  have hw : Module.finrank ℝ W ≤ d := U.finrank_range_le.trans
    (by rw [Module.finrank_pi,Fintype.card_fin]; exact hs)
  have hmem (x) (hx : E x) : f x - f x₀ ∈ W := by
    obtain ⟨z,hz⟩ := hf x hx
    rw [hz,hz₀,add_sub_add_left_eq_sub]
    exact ⟨z-z₀,map_sub U _ _⟩
  let g := fun x => if hx : E x then (⟨f x - f x₀,hmem x hx⟩ : W) else 0
  have hg (x) (hx : E x) : (g x).val = f x - f x₀ := by simp [g,hx]
  have hsize (x) (hx : E x) : ‖g x‖ ≤ 2^(m+l+2) * eps (l+1) := by
    change ‖(g x).val‖ ≤ _
    rw [hg x hx,show m+l+2 = m+1+(l+1) by omega,pow_add,eps,mul_one_div, mul_div_cancel_right₀ _ (by positivity),pow_succ,mul_two]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
    intro i
    rw [Pi.sub_apply,Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add (hb _ hx _) (hb _ h₀ _))
  obtain ⟨v,hv⟩ := one_ball g (eps_pos _) E h _ hsize
  refine ⟨_,fun x hx => hx.1, (eps_le (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw)) _)).trans hv,?_⟩
  intro x hx y hy i
  have h0 : ‖g x - g y‖ ≤ eps l := by
    rw [← sub_sub_sub_cancel_right (g x) (g y) v]
    apply (norm_sub_le _ _).trans ((add_le_add hx.2 hy.2).trans ?_)
    rw [Return.eps_add]
    norm_num [eps]
    linarith
  change ‖(g x).val - (g y).val‖ ≤ _ at h0
  rw [hg _ hx.1,hg _ hy.1,sub_sub_sub_cancel_right] at h0
  simpa only [Pi.sub_apply,Real.norm_eq_abs] using (norm_le_pi_norm (f x - f y) i).trans h0

def precision (A t : ℕ) := (A+8)*t^9
def loss (A : ℕ) := A + 6*A*(A+(A+8)+2)

lemma loss_bound (A : ℕ) (ht : 2 ≤ t) :
    A*t^8 + 3*(A*t^8)*(A*t^9 + precision A t + 2) +
      3*(A*t^8)*(A*t^9 + precision A t + 2) ≤ loss A * t^17 := by
  have h₁ := Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 8 ≤ 17)
  have h₂ : 2 ≤ 2*t^9 := Nat.le_mul_of_pos_right _ (by positivity)
  unfold precision loss
  calc
    _ ≤ A*t^17 + 3*(A*t^8)*(A*t^9 + (A+8)*t^9 + 2*t^9) +
        3*(A*t^8)*(A*t^9 + (A+8)*t^9 + 2*t^9) := by gcongr
    _ = _ := by ring

lemma joint_cell [NeZero p] (ht : 2 ≤ t) (Y : ZMod p → Vec r)
    (hY : Lifts (A*t^8) Y) (E : ZMod p → Prop) (f : ZMod p → I → ℝ)
    (hp : eps (A*t^8) ≤ pr E) (hb : ∀ x, E x → ∀ i, |f x i| ≤ (2:ℝ)^(A*t^9))
    (hf : ∃ d ≤ A*t^8, ∃ U : Vec d →ₗ[ℝ] (I → ℝ), ∃ c : I → ℝ, ∀ x, E x → ∃ z, f x = c + U z) :
    ∃ S : ZMod p → Prop, (∀ x, S x → E x) ∧ eps (loss A*t^17) ≤ pr S ∧
      (∀ x, S x → ∀ y, S y → ∀ i, |f x i - f y i| ≤ eps (precision A t)) ∧
      ∀ x, S x → ∀ y, S y → ∀ i, |Y x i - Y y i| ≤ eps (precision A t) := by
  obtain ⟨T,hT,hp',ht'⟩ := affine_cell f E hp hb hf (precision A t)
  have hd : A*t^8 ≤ A*t^9 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  obtain ⟨S,hS,hp'',hs⟩ := affine_cell Y T hp'
    (m := A*t^9) (fun x _ i => (hY.bound x i).trans (pow_le_pow_right₀ (by norm_num) hd))
    ⟨r,hY.size,LinearMap.id,0,fun x _ => ⟨Y x,by simp⟩⟩ (precision A t)
  exact ⟨S,fun x hx => hT _ (hS x hx),(eps_le (loss_bound A ht)).trans hp'',
    fun x hx y hy => ht' _ (hS x hx) _ (hS y hy),hs⟩

#print axioms affine_cell
#print axioms joint_cell
end RowProof
end Cyclic.Orders.NearFour.Exact
end
