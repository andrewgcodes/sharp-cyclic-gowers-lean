import OrdersCatalogueWaste

/-! Power bounds for the gap and the metric error. -/
noncomputable section
namespace Cyclic.Orders.Joint.Catalogue
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {B J n k : ℕ}
open Gradient (wide err Enough)
variable {M a H d : ℕ} {R : ℝ}

lemma error_eq (M : ℕ) (R : ℝ) :
    err M R = 6*(M:ℝ)^5*R := by
  unfold Gradient.err Gradient.triple Gradient.twice
  push_cast
  ring

lemma wide_eq (M : ℕ) : (wide M:ℝ) = (M:ℝ)^6 := by
  unfold wide Gradient.three
  push_cast
  ring

theorem enough_at (hM : 1 ≤ M) (hR : 0 ≤ R) :
    Enough (96*(M:ℝ)^605*R) M R := by
  have hh : (1:ℝ) ≤ M := by exact_mod_cast hM
  unfold Enough
  rw [error_eq,wide_eq]
  refine ⟨by positivity,?_,le_of_eq (by ring)⟩
  calc
    _ = 24*(M:ℝ)^29*R := by ring
    _ ≤ _ := by gcongr <;> norm_num

theorem need {L : ℝ} (h : 2^(3025*n+8*H+7) ≤ L) :
    Enough L ((width n+1)^5) (2^(8*H)) := by
  rw [width_succ]
  let M : ℕ := (2^n)^5
  have hh := enough_at (M:=M) (Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by decide)))
    (by positivity : (0:ℝ) ≤ 2^(8*H))
  have he : 96*(M:ℝ)^605*2^(8*H) ≤ L := by
    apply le_trans _ h
    rw [pow_add,pow_add _ (3025*n)]
    unfold M
    push_cast
    rw [← pow_mul _ n 5,← pow_mul,show n*5*605=3025*n by omega]
    rw [mul_comm _ ((2:ℝ)^7),mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  exact ⟨hh.1,hh.2.1.trans he,hh.2.2.trans he⟩

lemma radius_eq (B a d : ℕ) (R : ℝ) :
    radius (Fin d) B a R =
      (1+6*((a:ℝ)+1))*((B:ℝ)+1)^12300*R +
      (96*(d:ℝ)+12)*((a:ℝ)+1)*((B:ℝ)+1)^12330*R := by
  unfold radius Gradient.cost Gradient.price Rectify.loss Gradient.height Gradient.err Gradient.wide Gradient.three Gradient.triple Gradient.twice
  rw [Fintype.card_fin]
  push_cast
  generalize (B:ℝ)+1 = w
  ring

#print axioms need
#print axioms radius_eq
end Cyclic.Orders.Joint.Catalogue
end
