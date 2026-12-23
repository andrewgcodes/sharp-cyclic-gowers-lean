import OrdersRectifyRegion

/-! A constant cost suffices to remove the value at zero before
the coordinate-wise construction. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rectify
open Finset
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
  {π : E →+ G} {L R : ℝ} {M : ℕ}
variable {I : Type} [Fintype I]

def loss (I : Type) [Fintype I] (R : ℝ) := Fintype.card I*(4*(R+R))+R

theorem unbased (h : Long π L) (N : I → ℕ) (f : (I → ℤ) → G)
    (hR : 16*R ≤ L)
    (ha : ∀ i j, Valid (Within N) i j → Close π R (defect f i j)) :
    ∃ b : I → G, ∀ x, Within N x →
      Close π (loss I R) (f x - ∑ i, x i • b i) := by
  let F := fun x => f x - f 0
  have hz : Close π R (f 0) := by
    have hh := ha 0 0 ⟨within_zero _,within_zero _,by rw [zero_add];exact within_zero _⟩
    simpa [defect] using hh
  have he (x y) (hx : Within N x) (hy : Within N y) (hxy : Within N (x+y)) :
      Close π (R+R) (F x+F y-F (x+y)) := by
    have H := sub (ha x y ⟨hx,hy,hxy⟩) hz
    change Close _ _ (f x - f 0 + (f y - f 0) - (f (x+y) - f 0))
    convert H using 1
    unfold defect
    abel
  obtain ⟨b,hb⟩ := box h N F (sub_self _) (by linarith : 8*(R+R) ≤ L) he
  refine ⟨b,fun x hx => ?_⟩
  have H := (hb x hx).add hz
  rw [show F x - (∑ i, x i • b i)+f 0 = f x - ∑ i, x i • b i by unfold F;abel] at H
  exact H

lemma loss_mono {T : ℝ} (I : Type) [Fintype I] (h : R ≤ T) :
    loss I R ≤ loss I T := by
  unfold loss
  gcongr

lemma loss_nn (I : Type) [Fintype I] (h : 0 ≤ R) : 0 ≤ loss I R := by
  unfold loss
  positivity

theorem rectified {J : Type} [Fintype J] [Nonempty J]
    {S : (I → ℤ) → Prop} {N : I → ℕ} {v : J → I → ℤ}
    (hv : Region S (Within N) v) (h : Long π L)
    (hn : 0 ≤ R) (hL : (M:ℝ)^4*(4*R) ≤ L) (hR : 16*((M:ℝ)^100*R) ≤ L)
    (f : (I → ℤ) → G) (ha : ∀ x y, Valid S x y → Admissible π M R (defect f x y)) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ M^100 ∧ ∃ b : I → G,
      ∀ x, Within N x →
        Admissible π (M^2) ((M:ℝ)^2 * loss I ((M:ℝ)^100*R))
          (m • f x - ∑ i, x i • b i) := by
  obtain ⟨m,hm,hM,u,hu,he⟩ := rectify hv h hL f ha
  have hle := mul_le_mul_of_nonneg_right
    (show (m:ℝ) ≤ (M:ℝ)^100 by exact_mod_cast hM) hn
  obtain ⟨b,hb⟩ := unbased h N (fun x => m • f x-u x) (le_trans
    (mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ) ≤ 16)) hR) he
  refine ⟨m,hm,hM,b,fun x hx => ?_⟩
  obtain ⟨j,hj,hj',hu'⟩ := hu x hx
  refine ⟨j,hj,hj',?_⟩
  have h₀ := ((hb x hx).mono (loss_mono I hle)).nsmul j
  have eq : j • (m • f x - u x - ∑ i, x i • b i) =
      j • (m • f x - ∑ i, x i • b i) := by rw [smul_sub,smul_sub,hu',sub_zero,smul_sub]
  rw [eq] at h₀
  exact h₀.mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hj') (loss_nn I (mul_nonneg
    (pow_nonneg (Nat.cast_nonneg M) 100) hn)))

#print axioms unbased
#print axioms rectified
end Cyclic.Orders.Joint.Rectify
end
