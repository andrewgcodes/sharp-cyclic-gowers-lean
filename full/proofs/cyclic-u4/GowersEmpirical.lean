import GowersSamples
import GowersPositive

/-! Sampling the operator product with independent seed tuples. The bound
is mean-square at every point, before picking a single fixed tuple. -/

noncomputable section
open Finset
open scoped BigOperators
namespace Cyclic.Gowers.Glue
set_option autoImplicit false

variable {α β : Type} {τ γ ε J L : ℝ}
variable {p k d m : ℕ} [NeZero p]


def empirical (W : Weights (X p k)) (τ : ℝ) (i : Fin k) (y : Fin m → ZMod p)
    (F : X p k → ℝ) (x : X p k) :=
  W.avg τ x (fun ω => Function.update x i (point y ω))
    (fun ω => F (Function.update x i (point y ω)))

def approx (P : Fin k → Panel p k) (τ : ℝ) (Y : Seeds p k m) (l : List (Fin k))
    (F : X p k → ℝ) :=
  l.foldr (fun i => empirical (P i).W τ i (Y i)) F

omit [NeZero p] in
theorem empirical_unit (W : Weights (X p k)) (hτ : 0 < τ) (i : Fin k)
    (y : Fin m → ZMod p) {F : X p k → ℝ} (hf : unit F) : unit (empirical W τ i y F) :=
  fun x => W.avg_unit hτ x _ (fun _ => hf _)

omit [NeZero p] in
theorem approx_unit (P : Fin k → Panel p k) (hτ : 0 < τ) (Y : Seeds p k m)
    (l : List (Fin k)) {F : X p k → ℝ} (hf : unit F) : unit (approx P τ Y l F) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact empirical_unit _ hτ _ _ ih

theorem empirical_mse (W : Weights (X p k)) (hτ : 0 < τ) (hm : 0 < m) (i : Fin k)
    {F : X p k → ℝ} (hf : unit F) (x : X p k) :
    (𝔼 y : Fin m → ZMod p, (empirical W τ i y F x - op W τ i F x)^2) ≤
      4 / (τ^2 * count m) := by
  let w := fun (j : Fin W.J) (t : ZMod p) => W.w (Function.update x i t) j
  let f := fun t => F (Function.update x i t)
  let a := fun (y : Fin m → ZMod p) j => estimate y (fun t => w j t * f t)/(τ + estimate y (w j)) -
    (𝔼 t, w j t * f t)/(τ + 𝔼 t, w j t)
  have he (y : Fin m → ZMod p) :
      empirical W τ i y F x - op W τ i F x = ∑ j, W.w x j * a y j := by
    simp only [empirical,op,Weights.avg,Weights.moment,Weights.mass,a,w,f,estimate,
      mul_sub,sum_sub_distrib]
  simp only [he]
  apply le_trans (expect_le_expect (s := univ) (fun y _ =>
    sum_square (W.w x) (a y) (W.nonneg x) (W.total x)))
  rw [expect_sum_comm]
  let c := 4 / (τ^2 * count m)
  apply le_trans _ (show (∑ j, W.w x j * c) ≤ c by rw [← sum_mul,W.total,one_mul])
  refine sum_le_sum fun j _ => ?_
  rw [← mul_expect]
  exact mul_le_mul_of_nonneg_left (ratio_mse hm hτ (w := w j) (f := f)
    (fun _ => W.nonneg _ _) (fun _ => W.le_one _ _) (fun _ => hf _)) (W.nonneg _ _)

theorem seed_expect (i : Fin k) (F : Seeds p k m → ℝ) :
    (𝔼 Y, F Y) = 𝔼 y, 𝔼 Y, F (Function.update Y i y) := by
  apply Complex.ofReal_inj.mp
  simp only [Complex.ofReal_expect]
  conv_rhs => rw [expect_comm]
  exact (expect_update i (fun Y => ↑(F Y))).symm

omit [NeZero p] in
theorem approx_update (P : Fin k → Panel p k) (Y : Seeds p k m)
    (l : List (Fin k)) (F : X p k → ℝ) (i : Fin k) (hi : i ∉ l) (y : Fin m → ZMod p) :
    approx P τ (Function.update Y i y) l F = approx P τ Y l F := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at hi
    change empirical _ τ _ (Function.update Y i y j)
      (approx P τ (Function.update Y i y) l F) = _
    rw [Function.update_of_ne (Ne.symm hi.1), ih hi.2]
    rfl

omit [NeZero p] in
theorem empirical_mse_pass [Fintype α] (W : Weights (X p k)) (hτ : 0 < τ)
    (i : Fin k) (y : Fin m → ZMod p) {F : α → X p k → ℝ} {G : X p k → ℝ}
    (h : ∀ x, (𝔼 r, (F r x - G x)^2) ≤ γ^2) (x : X p k) :
    (𝔼 r, (empirical W τ i y (F r) x - empirical W τ i y G x)^2) ≤ γ^2 := by
  simp only [empirical, ← Weights.avg_sub]
  exact W.avg_mse hτ _ _ _ (fun _ => h _)

theorem approx_mse (P : Fin k → Panel p k) (hτ : 0 < τ) (hm : 0 < m)
    (hγ : 0 ≤ γ) (hw : 4 / (τ^2 * count m) ≤ γ^2)
    {F : X p k → ℝ} (hf : unit F) (l : List (Fin k)) (hl : l.Nodup) (x : X p k) :
    (𝔼 Y : Seeds p k m, (approx P τ Y l F x - chain P τ l F x)^2) ≤
      ((l.length:ℝ)*γ)^2 := by
  induction l generalizing x with
  | nil => simp [approx,chain]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    let W := (P i).W
    let G := chain P τ l F
    let A := fun Y : Seeds p k m => approx P τ Y l F
    let a := fun Y : Seeds p k m => empirical W τ i (Y i) (A Y) x - empirical W τ i (Y i) G x
    let b := fun Y : Seeds p k m => empirical W τ i (Y i) G x - op W τ i G x
    have ha : energy a ≤ ((l.length:ℝ)*γ)^2 := by
      unfold energy a A
      rw [seed_expect i]
      apply expect_le univ_nonempty
      intro y _
      simp only [Function.update_self, approx_update P _ _ _ i hi]
      exact empirical_mse_pass W hτ i y (F := A) (G := G) (ih hl) x
    have hb : energy b ≤ γ^2 := by
      unfold energy b
      rw [seed_expect i]
      simp only [Function.update_self, Fintype.expect_const]
      exact (empirical_mse W hτ hm i (chain_unit P hτ l hf) x).trans hw
    have he (Y : Seeds p k m) : approx P τ Y (i::l) F x - chain P τ (i::l) F x = a Y + b Y := by
      unfold a b
      rw [sub_add_sub_cancel]
      rfl
    simp only [he,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact mean_square_add a b (by positivity) hγ ha hb

theorem approx_fixed (P : Fin k → Panel p k) (hτ : 0 < τ) (hm : 0 < m)
    (hγ : 0 ≤ γ) (hw : 4 / (τ^2 * count m) ≤ γ^2)
    {F : X p k → ℝ} (hf : unit F) :
    ∃ Y : Seeds p k m,
      err (approx P τ Y (List.finRange k) F) (chain P τ (List.finRange k) F) ≤
        ((k:ℝ)*γ)^2 := by
  have he : (𝔼 Y : Seeds p k m, err (approx P τ Y (List.finRange k) F)
      (chain P τ (List.finRange k) F)) ≤ ((k:ℝ)*γ)^2 := by
    unfold err energy
    rw [expect_comm]
    refine expect_le univ_nonempty fun x _ => ?_
    simpa using approx_mse P hτ hm hγ hw hf (List.finRange k) (List.nodup_finRange k) x
  obtain ⟨Y,_,hY⟩ := exists_le_of_expect_le univ_nonempty he
  exact ⟨Y,hY⟩

#print axioms empirical_mse
#print axioms approx_fixed
end Cyclic.Gowers.Glue
