import OrdersPinBound

/-! All but the distinguished factor are compared along the
fibres of the difference map. No matching assumption is needed
for unconditional positivity. -/
noncomputable section
namespace Cyclic.Orders.Joint.Pin
open Finset
open scoped Classical BigOperators ComplexConjugate Pointwise
set_option autoImplicit false

variable {X G : Type} [Fintype X] [AddCommGroup G] {k : ℕ}

def score (x : X → G) (p : ℝ) (k : ℕ) (f : X → ℂ) :=
  moment x k f / p^(k+2)

theorem score_nonneg (x : X → G) {p : ℝ} (hp : 0 < p) (k : ℕ) (f : X → ℂ) :
    0 ≤ score x p k f :=
  div_nonneg (moment_nn x k f) (by positivity)

theorem chain {x : X → G} {p B ε κ : ℝ} (hx : Function.Injective x)
    (hp : 0 < p) (hB : 0 < B) (hc : Fintype.card X ≤ p)
    (hd : (letters x).card ≤ B*p) (hε : 0 ≤ ε) (hκ : 0 ≤ κ)
    (f : X → ℂ) (g : Fin k → X → ℂ) (hf : Gowers.Bdd f) (hg : ∀ i, Gowers.Bdd (g i))
    (hm : ∀ i, Matched x (g i) ε) (hf' : p*κ ≤ ‖∑ a, f a‖)
    (hg' : ∀ i, p*κ ≤ ‖∑ a, g i a‖) :
    κ^(2*(k+1)) / B^k - k*ε ≤ score x p k (fun a => f a * ∏ i, g i a) := by
  let v := weight f g
  let u := tag k x
  let q := (collision u v).re
  have h₁ : (p*κ)^(k+1) ≤ ‖∑ a, v a‖ := by
    rw [show v = weight f g from rfl,sum_weight,norm_mul,norm_prod,pow_succ']
    apply mul_le_mul hf' _ (by positivity) (norm_nonneg _)
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      prod_le_prod (s := univ) (f := fun _ : Fin k => p*κ) (by intros; positivity)
        (fun i _ => hg' i)
  have h₂ : ((p*κ)^(k+1))^2 ≤ (B*p)^k * q := by
    apply (pow_le_pow_left₀ (by positivity) h₁ 2).trans
    apply (collision_bound u v univ (fun a => mem_univ _)).trans
    apply mul_le_mul_of_nonneg_right _ (collision_nn _ _)
    simp only [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hd k
  have h₃ : κ^(2*(k+1)) / B^k ≤ q / p^(k+2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < p^k)
    calc
      _ = ((p*κ)^(k+1))^2 := by ring
      _ ≤ _ := h₂.trans_eq (by ring)
  apply sub_le_iff_le_add.mpr
  apply h₃.trans
  rw [score,div_le_iff₀ (by positivity)]
  apply (collision_upper hx hc hε f g hf hg hm).trans_eq
  rw [add_mul,div_mul_cancel₀ _ (by positivity),mul_comm (k*ε)]

#print axioms score_nonneg
#print axioms chain
end Cyclic.Orders.Joint.Pin
end
