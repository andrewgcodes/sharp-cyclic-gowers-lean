import OrdersNetworkNearFourTV

noncomputable section
namespace Cyclic.Orders.NearFour.Kernel
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open Law
variable {ω ι τ σ α β : Type}
  [Fintype ω] [Fintype ι] [Fintype τ] [Fintype σ] [Fintype α] [Fintype β]
variable {G : Type} [AddCommGroup G] [Fintype G]
variable {q : ℝ} {n r : ℕ}

/-- Compare laws against all bounded scores, independently of the size
of the conditioning alphabet. -/
def Close (p r : Law ω) (q : ℝ) :=
  ∀ f : ω → ℝ, (∀ i, |f i| ≤ 3*q) → |p.avg f - r.avg f| ≤ 1/q

def flat (P : Law G) (u : ℝ) (hu : 0 < u) : Law G where
  mass x := (P.mass x + u*(Law.unif G).mass x)/(1+u)
  nn x := div_nonneg (add_nonneg (P.nn _) (mul_nonneg hu.le ((Law.unif G).nn _))) (by positivity)
  total := by
    rw [← sum_div,sum_add_distrib,← mul_sum,P.total,(Law.unif G).total,mul_one,div_self]
    positivity

lemma flat_pos (P : Law G) {u : ℝ} (hu : 0 < u) (x : G) :
    0 < (flat P u hu).mass x :=
  div_pos (add_pos_of_nonneg_of_pos (P.nn _) (mul_pos hu (Law.unif_positive _))) (by positivity)

lemma flat_loss (P : Law G) {u : ℝ} (hu : 0 < u) :
    P.avg (fun x => -Real.log ((flat P u hu).mass x)) ≤ P.H + u := by
  conv_rhs => rw [Law.H,← P.avg_const u,← Law.avg_add]
  apply P.avg_mono
  intro i hi
  have h := Real.log_le_log (div_pos hi (by positivity : 0 < 1+u))
    (show P.mass i/(1+u) ≤ (flat P u hu).mass i from div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg hu.le ((Law.unif G).nn _))) (by positivity))
  rw [Real.log_div hi.ne' (by positivity)] at h
  linarith only [h, Real.log_le_sub_one_of_pos (by positivity : 0 < 1+u)]

lemma flat_bound (P : Law G) (hq : 1 ≤ q) (hg : Real.log (Fintype.card G) ≤ q) (x : G) :
    |-Real.log ((flat P (1/q) (by positivity)).mass x)| ≤ 3*q := by
  have hu : 0 < 1/q := by positivity
  have hl : 1/q ≤ 1 := one_div_le_one_div_of_le (by norm_num) hq |>.trans_eq (by norm_num)
  rw [abs_of_nonneg (neg_nonneg.mpr (Real.log_nonpos (flat_pos P hu x).le
    ((flat P (1/q) hu).le_one _)))]
  have h := Real.log_le_log (div_pos (mul_pos hu (Law.unif_positive x)) (by positivity : 0 < 1+1/q))
    (show 1/q*(Law.unif G).mass x/(1+1/q) ≤ (flat P (1/q) hu).mass x from
      div_le_div_of_nonneg_right (le_add_of_nonneg_left (P.nn _)) (by positivity))
  rw [Real.log_div (by have := Law.unif_positive x; positivity) (by positivity),
    Real.log_mul hu.ne' (Law.unif_positive x).ne', show (Law.unif G).mass x =
      (Fintype.card G:ℝ)⁻¹ from rfl,Real.log_inv,show Real.log (1/q) = -Real.log q by rw [one_div,Real.log_inv]] at h
  linarith only [hq,hl,h,hg,Real.log_le_sub_one_of_pos (by positivity : 0 < q),
    Real.log_le_sub_one_of_pos (by positivity : 0 < 1+1/q)]

lemma Close.symm {P Q : Law ω} (h : Close P Q q) : Close Q P q := by
  intro f hf
  rw [abs_sub_comm]
  exact h f hf

lemma Close.map {P Q : Law ω} (h : Close P Q q) (m : ω → α) : Close (P.map m) (Q.map m) q := by
  intro f hf
  rw [avg_map,avg_map]
  exact h _ (fun _ => hf _)

lemma cross_cond (p : Law ω) (X : ω → G) (Y : ω → α) (R : α → Law G) (u : ℝ) (hu : 0 < u) :
    p.cond X Y ≤ p.avg (fun i => -Real.log ((flat (R (Y i)) u hu).mass (X i))) := by
  rw [chain]
  refine le_trans ?_ (p.avg_post Y (fun y i => -Real.log ((flat (R y) u hu).mass (X i)))).le
  apply avg_mono
  intro y _
  unfold ent
  simpa only [avg_map] using ((p.post Y y).map X).H_le_cross (flat (R y) u hu)
    (fun x _ => flat_pos _ _ _)

lemma own_cond (p : Law ω) (X : ω → G) (Y : ω → α) (u : ℝ) (hu : 0 < u) :
    let R := fun y => (p.post Y y).map X
    p.avg (fun i => -Real.log ((flat (R (Y i)) u hu).mass (X i))) ≤ p.cond X Y + u := by
  intro R
  rw [chain,← p.avg_post Y (fun y i => -Real.log ((flat (R y) u hu).mass (X i)))]
  conv_rhs => rw [← (p.map Y).avg_const u,← avg_add]
  apply avg_mono
  intro y _
  simpa only [avg_map] using! flat_loss ((p.post Y y).map X) hu

lemma Close.cond_le {p : Law ω} {p' : Law ι} (X : ω → G) (Y : ω → α)
    (X' : ι → G) (Y' : ι → α) (h : Close (p.map (X ⊗ᵥ Y)) (p'.map (X' ⊗ᵥ Y')) q)
    (hq : 1 ≤ q) (hg : Real.log (Fintype.card G) ≤ q) :
    p.cond X Y ≤ p'.cond X' Y' + 2/q := by
  let R := fun y => (p'.post Y' y).map X'
  have hu : 0 < 1/q := by positivity
  have ht := h (fun z => -Real.log ((flat (R z.2) (1/q) hu).mass z.1))
    (fun _ => flat_bound _ hq hg _)
  simp only [avg_map,pair] at ht
  have hr := own_cond p' X' Y' _ hu
  dsimp only at hr
  unfold R at ht
  rw [show 2/q = 1/q + 1/q by ring]
  linarith only [cross_cond p X Y (fun y => (p'.post Y' y).map X') _ hu,le_trans
    (le_abs_self _) ht,hr]

#print axioms Close.cond_le

end Cyclic.Orders.NearFour.Kernel
end
