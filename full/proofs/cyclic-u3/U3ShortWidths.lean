import U3ShortBasis

/-! The quantitative induction step. Bounding the sum of absolute
coordinates at once avoids a dimension factor at each step. -/

noncomputable section
namespace Cyclic.U3.Short
open Module Finset
set_option autoImplicit false

variable {ι : Type} {Λ : Submodule ℤ (ι → ℤ)} {r : ℕ} {R : ℝ}

def MassBound (b : Basis (Fin r) ℤ Λ) : Prop :=
  ∀ l : ℝ, 0 < l → Lower Λ l → ∀ T : ℝ, 0 ≤ T → ∀ x : Λ, Inside T x.val →
    l * mass b x ≤ (16 : ℝ)^r * T

structure Estimate (R : ℝ) (b : Basis (Fin r) ℤ Λ) (W : Fin r → ℕ) : Prop where
  positive : ∀ i, 0 < W i
  product : (∏ i, (1+W i)) ≤ 2^(8*r^2) * (box Λ R).ncard
  coord : ∀ m : ℕ, 0 < m → ∀ x : Λ, Inside (m*R) x.val →
    ∀ i, (b.repr x i).natAbs ≤ m * W i
  total : MassBound b

namespace Pivot
variable (p : Pivot Λ) (b : Basis (Fin r) ℤ p.image)

lemma mass_step (h : MassBound b) {x : Λ} {T : ℝ} (ht : 0 ≤ T) (hx : Inside T x.val) :
    (p.len : ℝ) * mass (p.basis b) x ≤ (16 : ℝ)^(r+1) * T := by
  have hp := p.posR
  have h₁ := h ((p.len : ℝ)^2/2) (by positivity) p.image_lower
    (2 * p.len * T) (by positivity) _ (p.project_bound hx)
  have h₂ : (p.len : ℝ) * mass b (p.project x) ≤ 4 * 16^r * T := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [h₁]
  have h₃ : T ≤ (16 : ℝ)^r * T := le_mul_of_one_le_left ht (one_le_pow₀ (by norm_num))
  rw [p.mass_eq,pow_succ]
  linarith only [h₂,h₃,p.head_bound b hx,ht]

lemma basis_mass_bound (h : MassBound b) : MassBound (p.basis b) := by
  intro l _ hl T ht x hx
  have hv : p.v ≠ 0 := by
    intro he
    have hc := p.entry
    rw [he,Submodule.coe_zero,Pi.zero_apply] at hc
    exact (Nat.cast_ne_zero.mpr p.pos.ne') hc.symm
  obtain ⟨j,hj⟩ := hl p.v hv
  have hu := hj.trans (p.upper j)
  exact (mul_le_mul_of_nonneg_right hu (mass_nonneg _ _)).trans (p.mass_step b h ht hx)

def headWidth (R : ℝ) (r : ℕ) : ℕ := 4 * 16^(r+1) * p.copies R

def widths (R : ℝ) (W : Fin r → ℕ) : Fin (r+1) → ℕ :=
  Fin.cons (p.headWidth R r) (fun i => 4 * W i)

lemma headWidth_pos (R : ℝ) (r : ℕ) : 0 < p.headWidth R r :=
  Nat.mul_pos (by positivity) p.copies_pos

lemma headWidth_le (R : ℝ) (r : ℕ) :
    1 + p.headWidth R r ≤ 8 * 16^(r+1) * p.copies R := by
  have h := p.headWidth_pos R r
  exact (Nat.add_le_add_right h _).trans_eq (by unfold headWidth; ring)

lemma head_coord (h : MassBound b) (hR : 0 < R) (m : ℕ) {x : Λ} (hx : Inside (m*R) x.val) :
    ((p.basis b).repr x 0).natAbs ≤ m * p.headWidth R r := by
  have hp := p.posR
  have h₁ := p.mass_step b h (by positivity : 0 ≤ (m:ℝ) * R) hx
  have h₂ := (mul_le_mul_of_nonneg_left (coord_le_mass (p.basis b) x 0) hp.le).trans h₁
  have h₃ := mul_le_mul_of_nonneg_left (p.copies_cover R)
    (by positivity : 0 ≤ (16 : ℝ)^(r+1) * m)
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [natAbs_real,headWidth]
  push_cast
  apply le_of_mul_le_mul_left _ hp
  linarith only [h₂,h₃]

lemma coord_step {W : Fin r → ℕ} (h : Estimate (p.radius R) b W) (hR : 0 < R)
    (m : ℕ) (hm : 0 < m) (x : Λ) (hx : Inside (m*R) x.val) (j : Fin (r+1)) :
    ((p.basis b).repr x j).natAbs ≤ m * p.widths R W j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [widths,Fin.cons_zero]
    exact p.head_coord b h.total hR m hx
  · rw [widths,Fin.cons_succ,p.tail]
    have he : Inside (((4*m : ℕ) : ℝ) * p.radius R) (p.project x).val := by
      rw [radius,Nat.cast_mul,Nat.cast_ofNat,
        show (4:ℝ)*m*((p.len : ℝ)*R/2) = 2*p.len*(m*R) by ring]
      exact p.project_bound hx
    exact (h.coord (4*m) (by positivity) _ he i).trans_eq (by ring)

lemma product_step [Fintype ι] {W : Fin r → ℕ} (h : Estimate (p.radius R) b W)
    (hR : 0 < R) : (∏ i, (1+p.widths R W i)) ≤ 2^(8*(r+1)^2) * (box Λ R).ncard := by
  have ht : (∏ i, (1 + 4 * W i)) ≤ 4^r * (∏ i, (1 + W i)) := by
    have hs (i) (_ : i ∈ univ) : 1+4*W i ≤ 4*(1+W i) := by omega
    simpa only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using prod_le_prod' hs
  have hp : 8*16^(r+1)*4^r*2^(8*r^2) ≤ 2^(8*(r+1)^2) := by
    rw [show 8 = (2:ℕ)^3 by rfl,show 16 = (2:ℕ)^4 by rfl,show 4 = (2:ℕ)^2 by rfl]
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  rw [Fin.prod_univ_succ]
  simp only [widths,Fin.cons_zero,Fin.cons_succ]
  calc
    _ ≤ (8 * 16^(r+1) * p.copies R) *
        (4^r*(2^(8*r^2) * (box p.image (p.radius R)).ncard)) :=
      Nat.mul_le_mul (p.headWidth_le R r) (ht.trans (Nat.mul_le_mul_left _ h.product))
    _ = (8*16^(r+1)*4^r*2^(8*r^2)) *
        (p.copies R * (box p.image (p.radius R)).ncard) := by ring
    _ ≤ _ := Nat.mul_le_mul hp (p.box_count hR)

theorem step [Fintype ι] {W : Fin r → ℕ} (h : Estimate (p.radius R) b W) (hR : 0 < R) :
    Estimate R (p.basis b) (p.widths R W) where
  positive i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [widths,Fin.cons_zero]
      exact p.headWidth_pos _ _
    · rw [widths,Fin.cons_succ]
      exact Nat.mul_pos (by decide) (h.positive j)
  product := p.product_step b h hR
  coord := p.coord_step b h hR
  total := p.basis_mass_bound b h.total

end Pivot
#print axioms Pivot.mass_step
#print axioms Pivot.product_step
#print axioms Pivot.step
end Cyclic.U3.Short
end
