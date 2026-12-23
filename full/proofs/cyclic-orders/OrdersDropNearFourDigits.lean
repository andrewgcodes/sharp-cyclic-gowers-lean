import OrdersDropNearFourRank
import U3DenomPlaces
import OrdersShortNearFourDefs

/-! Independent integer coordinates suffice: extending the real readout is
a rational linear solve. The generator cost is charged to the product
of the widths, including a translate for signed endpoints. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Module Sharp Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
namespace Extract
open U3.Denom

variable {ι : Type} [Fintype ι] {r n q : ℕ}

lemma readout {Λ : Submodule ℤ (ι → ℤ)}
    (f : Λ →ₗ[ℤ] (Fin (finrank ℤ Λ) → ℤ)) (hf : Function.Injective f)
    (D : Λ →ₗ[ℤ] ℝ) :
    ∃ U : Fin (finrank ℤ Λ) → ℝ, ∀ x, D x = ev U (f x) := by
  let r := finrank ℤ Λ
  let b := finBasis ℤ Λ
  let F := (rational (Fin r)).comp f
  have hi : Function.Injective F := rat_inj.comp hf
  have hb : LinearIndependent ℚ (F ∘ b) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).mp
      (b.linearIndependent.map' F (LinearMap.ker_eq_bot.mpr hi))
  let a := basisOfLinearIndependentOfCardEqFinrank' (F ∘ b) hb
    (by rw [Module.finrank_fintype_fun_eq_card])
  let L := a.constr ℚ (D ∘ b)
  have he : (L.restrictScalars ℤ).comp F = D := by
    apply b.ext
    intro i
    change L ((F ∘ b) i) = (D ∘ b) i
    have ha : (F ∘ b) i = a i := by simp [a]
    rw [ha]
    exact a.constr_basis _ _ _
  refine ⟨fun i => L (Pi.single i 1), fun x => ?_⟩
  have hd : F x = ∑ i : Fin r, (f x i) • (Pi.single i (1:ℚ) : Fin r → ℚ) := by
    funext i
    simp [F,rational,Finset.sum_apply,Pi.single_apply]
  exact (LinearMap.congr_fun he x).symm.trans (by
    change L (F x) = _
    rw [hd,map_sum]
    simp only [ev,map_zsmul]
    rfl)

def gen (n : ℕ) (W : Fin r → ℕ) (b : Fin r → ℝ) (j : Fin (dim n W)) :=
  let t := position n W j
  (((2^n:ℕ):ℤ)^t.2.val) • b t.1

theorem split_frequency_value (hn : 2 ≤ n) (W : Fin r → ℕ)
    (z : Fin r → ℤ) (hz : ∀ i, (z i).natAbs ≤ W i) (b : Fin r → ℝ) :
    ∑ j, digits n 1 W z j • gen n W b j =
      ∑ i, (z i + (W i:ℤ)) • b i := by
  let F := fun t : Pos n W =>
    digit (2^n) t.2.val (shifted 1 (W t.1) (z t.1) / 1) •
      ((((2^n:ℕ):ℤ)^t.2.val) • b t.1)
  apply (sum_position n W F).trans
  apply sum_congr rfl
  intro i _
  have hx : (z i).natAbs ≤ 1*W i := by simpa using hz i
  have he := digits_sum (shifted_lt (by decide : 0 < 1) hn hx)
  have hh : (↑(shifted 1 (W i) (z i) / 1) : ℤ) = z i + (W i:ℤ) := by
    rw [Nat.div_one,shifted_cast hx,Nat.cast_one,one_mul]
  rw [← hh,← he,sum_smul]
  apply sum_congr rfl
  intro j _
  rw [mul_comm,mul_smul]



lemma dim_bound (hn : 2 ≤ n) (W : Fin r → ℕ)
    (hw : (∏ i, (1+W i)) ≤ 2^(n*q)) : dim n W ≤ q+2*r := by
  have h : ∑ i, Nat.log (2^n) (1+W i) ≤ q := by
    apply (Nat.pow_le_pow_iff_right (base_large hn)).mp
    rw [← prod_pow_eq_pow_sum]
    apply (prod_le_prod' (fun i _ => Nat.pow_log_le_self (2^n)
      (show 1+W i ≠ 0 by omega))).trans
    rw [← pow_mul]
    exact hw
  have hd : dim n W = ∑ i, places n (W i) := by
    rw [dim,Fintype.card_sigma]
    exact sum_congr rfl (fun i _ => Fintype.card_fin _)
  rw [hd]
  simp only [Fintype.card_fin,places,sum_add_distrib,sum_const,card_univ,smul_eq_mul]
  omega

lemma split (hn : 2 ≤ n) (W : Fin r → ℕ) (b : Fin r → ℝ)
    (hw : (∏ i, (1+W i)) ≤ 2^(n*q)) :
    ∃ (k : ℕ) (U : Fin k → ℝ), k ≤ q+2*r+1 ∧
      ∀ z : Fin r → ℤ, (∀ i, (z i : ℤ).natAbs ≤ W i) → IBox n U (ev b z) := by
  let a := -(∑ i, (W i:ℤ) • b i)
  let γ : Fin (dim n W+1) → ℝ := Fin.cons a (gen n W b)
  refine ⟨_,γ,Nat.add_le_add_right (dim_bound hn W hw) 1,fun z hz => ?_⟩
  let u : Fin (dim n W + 1) → ℤ := Fin.cons 1 (digits n 1 W z)
  refine ⟨u,?_,?_⟩
  · rw [Fin.forall_fin_succ]
    simp only [u,Fin.cons_zero,Fin.cons_succ]
    exact ⟨Nat.one_le_two_pow,digits_bound n 1 W z⟩
  · rw [ev,ev,Fin.sum_univ_succ]
    simp only [u,γ,Fin.cons_zero,Fin.cons_succ,one_smul]
    rw [split_frequency_value hn W _ hz]
    simp only [a,add_smul,sum_add_distrib]
    abel

end Extract
end Cyclic.Orders.NearFour
end
