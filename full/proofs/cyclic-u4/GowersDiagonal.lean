import GowersDiagonalStart

/-! The full real diagonal lemma on prime cyclic groups. -/
noncomputable section
open Finset
open scoped BigOperators ComplexConjugate
namespace Cyclic.Gowers
set_option autoImplicit false

variable {H : Type} [AddCommGroup H] [Fintype H] {d : ℕ}

variable {p : ℕ} [Fact (Nat.Prime p)]

omit [Fintype H] in
theorem shifts_shifts {m n : ℕ} (g : H → ℝ) (v : Fin m → H) (w : Fin n → H) :
    ∃ u : Fin (n*m) → H, shifts (shifts g v) w = shifts g u := by
  let e : Fin n × Fin m ≃ Fin (n*m) := finProdFinEquiv
  refine ⟨fun i => w (e.symm i).1 + v (e.symm i).2, ?_⟩
  funext x
  unfold shifts
  rw [← Fintype.prod_prod_type (fun ij : Fin n × Fin m => g (x+w ij.1+v ij.2))]
  exact Fintype.prod_equiv e _ _ fun ij => by simp [add_assoc]

theorem rescale_all (hd : 0 < d) {f : ZMod p → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (g : ZMod p → ℝ) (c : Fin d → ZMod p) (hc : ∀ i, c i ≠ 0)
    (l : Fin d → ℕ) (hl : ∀ i, 0 < l i) (k : ZMod p) (hk : ∀ i, k * l i = c i)
    (s : Finset (Fin d)) :
    ∃ v : Fin (∏ i ∈ s, l i) → ZMod p, joint c f g ^ (∏ i ∈ s, l i) ≤
      joint (fun i => if i ∈ s then k else c i) f (shifts g v) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, pow_one, notMem_empty, if_false]
    exact ⟨fun _ => 0, by simp [show shifts g (fun _ : Fin 1 => 0) = g by
      funext x; simp [shifts]]⟩
  | @insert i s hi ih =>
    obtain ⟨v,hv⟩ := ih
    let C := fun j => if j ∈ s then k else c j
    have he : C i = c i := if_neg hi
    have hu : Function.update C i k = fun j => if j ∈ insert i s then k else c j := by
      funext j
      by_cases hj : j = i <;> simp [C,hj]
    obtain ⟨w,hw⟩ := joint_rescale i C hf (shifts g v) (he.symm ▸ hc i) (hl i)
      (show k * l i = C i by rw [hk,he])
    obtain ⟨u,hu'⟩ := shifts_shifts g v w
    rw [hu,hu'] at hw
    rw [prod_insert hi]
    refine ⟨u, ?_⟩
    rw [pow_mul, pow_right_comm]
    exact (pow_le_pow_left₀ (pow_nonneg (joint_nonneg hd _ _ _) _) hv _).trans hw

def multiplicity (i : Fin d) : ℕ := d.factorial / (i.val+1)

def copiesDiag (d : ℕ) := d.factorial^(d-1)

theorem multiplicity_mul (i : Fin d) : multiplicity i * (i.val+1) = d.factorial :=
  Nat.div_mul_cancel (Nat.dvd_factorial (by omega) (by omega))

theorem multiplicity_pos (i : Fin d) : 0 < multiplicity i := by
  have h := multiplicity_mul i
  by_contra! hn
  rw [Nat.eq_zero_of_le_zero hn, zero_mul] at h
  exact (Nat.factorial_pos d).ne h

theorem factorial_prod (d : ℕ) : (∏ i : Fin d, (i.val+1)) = d.factorial := by
  rw [Fin.prod_univ_eq_prod_range (fun n => n+1), prod_range_add_one_eq_factorial]

theorem copiesDiag_eq (hd : 0 < d) : (∏ i : Fin d, multiplicity i) = copiesDiag d := by
  apply Nat.mul_right_cancel (Nat.factorial_pos d)
  conv_lhs => rhs; rw [← factorial_prod]
  rw [← prod_mul_distrib]
  simp only [multiplicity_mul, prod_const, card_univ, Fintype.card_fin, copiesDiag,
    ← pow_succ, Nat.sub_add_cancel hd]

def commonSlope (d : ℕ) : ZMod p := -((d.factorial : ZMod p)⁻¹)

theorem factorial_ne (hp : d < p) : (d.factorial : ZMod p) ≠ 0 := by
  rw [← factorial_prod, Nat.cast_prod]
  exact prod_ne_zero_iff.mpr fun i _ => index_ne hp i

theorem commonSlope_mul (hp : d < p) (i : Fin d) :
    (commonSlope d : ZMod p) * (multiplicity i : ZMod p) = slope i := by
  apply mul_right_cancel₀ (index_ne hp i)
  rw [mul_assoc, ← Nat.cast_mul, multiplicity_mul, commonSlope, slope,
    neg_mul, neg_mul, inv_mul_cancel₀ (factorial_ne hp), inv_mul_cancel₀ (index_ne hp i)]

theorem S_scale {k : ZMod p} (hk : k ≠ 0) (f : ZMod p → ℝ) (h : Fin d → ZMod p) :
    S (fun x => f (k*x)) h = S f (fun i => k * h i) := by
  unfold S
  refine Fintype.expect_equiv (Equiv.mulLeft₀ k hk) _ _ fun x => ?_
  simp [vertex, mul_add, mul_sum]

theorem joint_translate (hd : 0 < d) {k : ZMod p} (hk : k ≠ 0) (f g : ZMod p → ℝ) :
    ∃ t, joint (d := d) (fun _ => k) f g ≤
      U d (fun x => (↑(f x * g (k*(x+t))) : ℂ)) ^ (2^d) := by
  have h := S_mul hd f (fun x => g (k*x))
  simp only [S_scale hk] at h
  obtain ⟨t,_,ht⟩ := exists_le_of_le_expect univ_nonempty h.ge
  exact ⟨t,ht⟩

/-- The output factors are restrictions along the common affine direction
(-1/d!, …, -1/d!), with arbitrary translates of their arguments. -/
def diagonalProduct (B : (Fin d → ZMod p) → ℝ) (a : Fin d → ZMod p)
    (b : Fin (copiesDiag d) → ZMod p) (x : ZMod p) :=
  ∏ j, B (fun i => a i + (commonSlope d * x + b j))

theorem diagonalProduct_bound {B : (Fin d → ZMod p) → ℝ} (hB : ∀ h, |B h| ≤ 1)
    (a : Fin d → ZMod p) (b : Fin (copiesDiag d) → ZMod p) (x : ZMod p) :
    |diagonalProduct B a b x| ≤ 1 := by
  rw [diagonalProduct, abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) fun _ _ => hB _

theorem diagonal_lemma (hd : 0 < d) (hp : d < p) {f : ZMod p → ℝ}
    (hf : ∀ x, |f x| ≤ 1) {B : (Fin d → ZMod p) → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hc : η ≤ 𝔼 h, S f h * B h) :
    ∃ (a : Fin d → ZMod p) (b : Fin (copiesDiag d) → ZMod p),
      η ^ copiesDiag d ≤ U d (fun x => (↑(f x * diagonalProduct B a b x) : ℂ)) := by
  obtain ⟨a,ha⟩ := diagonal_select hd hp hf hη hc
  have hs := rescale_all hd hf (diagonal a B) slope (slope_ne hp) multiplicity
    multiplicity_pos (commonSlope d) (commonSlope_mul hp) univ
  rw [copiesDiag_eq hd] at hs
  simp only [mem_univ, if_true] at hs
  obtain ⟨v,hv⟩ := hs
  have hk : (commonSlope d : ZMod p) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (factorial_ne hp))
  obtain ⟨t,ht⟩ := joint_translate hd hk f (shifts (diagonal a B) v)
  let b := fun j => commonSlope d * t + v j
  have he (x : ZMod p) : shifts (diagonal a B) v (commonSlope d * (x+t)) =
      diagonalProduct B a b x := by
    simp only [shifts, diagonal, diagonalProduct, b, mul_add, add_assoc]
  simp only [he] at ht
  refine ⟨a,b,?_⟩
  apply (pow_le_pow_iff_left₀ (pow_nonneg hη _) (U_nonneg _ _)
    (show (2:ℕ)^d ≠ 0 by positivity)).mp
  rw [pow_right_comm]
  exact ((pow_le_pow_left₀ (pow_nonneg hη _) ha _).trans hv).trans ht

#print axioms rescale_all
#print axioms diagonal_lemma
end Cyclic.Gowers
