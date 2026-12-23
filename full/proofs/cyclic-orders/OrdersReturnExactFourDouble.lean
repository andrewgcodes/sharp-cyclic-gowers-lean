import OrdersReturnExactFourCube

/-! For two steps, one diagonal displacement is minus the first step
and the other is minus half the second. Average against the given
positive kernel before choosing the two common offsets. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Test
open Finset Gowers
open Cube (pr pr_mono)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
namespace Diagonal
variable {X H : Type} [Fintype X] [Nonempty X] [AddCommGroup H] [Fintype H] {p m : ℕ}

variable [Fact (Nat.Prime p)]

lemma shift_diagonal (hp : 2 < p) (V : Index p → Form m) (l : Vec m)
    {f : ZMod p → ℝ} (hf : Glue.unit f) :
    raw V l f ^ 4 ≤ 𝔼 z, raw (diag V z) l f := by
  let L : Space p →+ ZMod p := AddMonoidHom.snd _ _
  let r : ZMod p →+ Space p := AddMonoidHom.mk' (fun a => ((-a,-a),a))
    (by intro a b; simp [Prod.mk_add_mk];abel)
  let s : ZMod p →+ Space p := AddMonoidHom.mk' (fun a => ((-(a/2),-(a/2)),a))
    (by intro a b; simp [Prod.mk_add_mk,add_div];abel)
  let g : Space p → ℂ := fun z => ↑(f (z.2+z.1.1) * f (z.2+z.1.2))
  let h : Space p → ℂ := fun z => ↑(f (z.2+z.1.1+z.1.2))
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2:ℕ) : ZMod p) ≠ 0
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp
  refine local_step V l f L r s (fun _ _ => by simp [L]) (fun _ => rfl) (fun _ => rfl)
    g h ?_ ?_ ?_ ?_ ?_
  · intro z
    unfold g
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul]
    exact mul_le_one₀ (hf _) (abs_nonneg _) (hf _)
  · intro z
    unfold h
    rw [Complex.norm_real,Real.norm_eq_abs]; exact hf _
  · intro z a
    simp only [g,r,Prod.fst_add,Prod.snd_add,AddMonoidHom.mk'_apply]
    rw [show z.2+a+(z.1.1 + -a) = z.2+z.1.1 by abel,
      show z.2+a+(z.1.2 + -a) = z.2+z.1.2 by abel]
  · intro z b
    simp only [h,s,Prod.fst_add,Prod.snd_add,AddMonoidHom.mk'_apply]
    rw [show z.2+b+(z.1.1 + -(b/2))+(z.1.2 + -(b/2)) = z.2+z.1.1+z.1.2 by
      have hh : b/2 + b/2 = b := by rw [← two_mul,mul_div_cancel₀ _ h2]
      linear_combination -hh]
  · intro z
    simp only [summand,box,factor,g,h,show L z = z.2 from rfl,Complex.ofReal_mul]
    ring

lemma shift_proper (V : Index p → Form m) (l : Vec m)
    {f : ZMod p → ℝ} (hf : Glue.unit f) :
    raw V l f ^ 4 ≤ 𝔼 z, raw (proper V z) l f := by
  let L : Space p →+ ZMod p :=
    AddMonoidHom.mk' (fun z => z.2+z.1.1+z.1.2) (by intro x y; simp only [Prod.fst_add, Prod.snd_add]; abel)
  let r : ZMod p →+ Space p := AddMonoidHom.mk' (fun a => ((a,0),0))
    (by intro a b; simp [Prod.mk_add_mk])
  let s : ZMod p →+ Space p := AddMonoidHom.mk' (fun a => ((0,a),0))
    (by intro a b; simp [Prod.mk_add_mk])
  let g : Space p → ℂ := fun z => ↑(f z.2 * f (z.2+z.1.2))
  let h : Space p → ℂ := fun z => ↑(f (z.2+z.1.1))
  refine local_step V l f L r s (fun _ _ => by simp [L,add_assoc])
    (fun _ => by simp [L,r]) (fun _ => by simp [L,s]) g h ?_ ?_ ?_ ?_ ?_
  · intro z
    unfold g
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul]
    exact mul_le_one₀ (hf _) (abs_nonneg _) (hf _)
  · intro z
    unfold h
    rw [Complex.norm_real,Real.norm_eq_abs]; exact hf _
  · intro z a; simp [g,r]
  · intro z b; simp [h,s]
  · intro z
    simp only [summand,box,factor,g,h,L,AddMonoidHom.mk'_apply,
      Complex.ofReal_mul]
    ring

lemma weighted (γ : Fin m → ZMod p) (w f : ZMod p → ℝ)
    (hw : ∀ y, 0 < w y) (h1 : (𝔼 y, w y) = 1) (hf : Glue.unit f)
    (V : Index p → Form m) (D : Index p → Index p → Form m)
    (h : ∀ l F, Glue.unit F → raw V l F ^ 4 ≤ 𝔼 z, raw (D z) l F) :
    ∃ s, (mean γ w f V)^4 ≤ mean γ w f (D s) := by
  suffices hh : (mean γ w f V)^4 ≤ 𝔼 s, mean γ w f (D s) by
    obtain ⟨s,_,hs⟩ := exists_le_of_le_expect univ_nonempty hh
    exact ⟨s,hs⟩
  simp only [mean_eq]
  refine (weight_fourth w hw h1 _).trans ?_
  conv_rhs => rw [expect_comm]
  refine expect_le_expect fun y _ => ?_
  rw [← mul_expect]
  exact mul_le_mul_of_nonneg_left (h _ _ (doubled_unit hf y)) (hw y).le

end Diagonal

theorem doubling : Doubling := by
  intro p m _ hp γ w f hw h1 hf V
  exact ⟨Diagonal.weighted γ w f hw h1 hf V (diag V) (fun l _ => Diagonal.shift_diagonal hp V l),
    Diagonal.weighted γ w f hw h1 hf V (proper V) (fun l _ => Diagonal.shift_proper V l)⟩

#print axioms doubling
end Cyclic.Orders.NearFour.Exact.Test
end
