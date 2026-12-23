import OrdersNetworkFlagOperator

noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators Pointwise ComplexConjugate
set_option autoImplicit false
variable {p r d n L : ℕ} [NeZero p]
namespace BoxSmooth

variable {w : Fin r → ZMod p → ℝ} {s : Finset (Fin r)} {i : Fin r}

def exchange (p : ℕ) (i : Fin r) :
    (Steps p r × ZMod p) ≃ (Steps p r × ZMod p) :=
  Function.Involutive.toPerm (fun a => (Function.update a.1 i a.2,a.1 i))
    (by intro a; simp)

omit [NeZero p] in
lemma swap_weight (w : Fin r → ZMod p → ℝ) (y : Steps p r) (z : ZMod p) (i) :
    density w (Function.update y i z) * w i (y i) = w i z * density w y := by
  have he : (∏ j ∈ univ.erase i, w j (Function.update y i z j)) =
      ∏ j ∈ univ.erase i, w j (y j) := by
    refine prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [density,density,← mul_prod_erase _ _ (mem_univ i),he,Function.update_self,
    ← mul_prod_erase _ (fun j => w j (y j)) (mem_univ i)]
  ring

omit [NeZero p] in
lemma select_insert (hi : i ∉ s) (y : Steps p r) (z : ZMod p) :
    select (insert i s) (Function.update y i z) = Pi.single i z + select s y := by
  funext j
  by_cases hj : j = i
  · subst j; simp [select,hi]
  simp [select,hj]

lemma conv_insert (hw : Valid w) (hi : i ∉ s) (m : Array p r) :
    conv w (insert i s) m = along (w i) i (conv w s m) := by
  funext h ξ
  let g (y) := density w y * m (h + select (insert i s) y) ξ
  have h₀ (y) : (𝔼 z, g y * w i z) = g y := by rw [← mul_expect,hw.mean,mul_one]
  change (𝔼 y, g y) = _
  conv_lhs => arg 2; ext y; rw [← h₀ y]
  simp only [along,conv,mul_expect]
  conv_rhs => rw [expect_comm]
  rw [← expect_product',← expect_product',univ_product_univ]
  symm
  apply Fintype.expect_equiv (exchange p i)
  rintro ⟨y,z⟩
  change w i z * (density w y * m (h+Pi.single i z+select s y) ξ) =
    (density w (Function.update y i z) * m (h+select (insert i s) (Function.update y i z)) ξ) *
      w i (y i)
  rw [select_insert hi,← add_assoc,mul_right_comm (density w _),swap_weight,mul_assoc]

lemma along_rev (u : ZMod p → ℝ) (w : Fin r → ZMod p → ℝ)
    (s : Finset (Fin r)) (i : Fin r) (m : Array p r) :
    along u i (rev w s m) = rev w s (along u i m) := by
  funext h ξ
  simp only [along,rev,mul_expect]
  rw [expect_comm]
  exact expect_congr rfl fun y _ => expect_congr rfl fun z _ => by
    rw [show h+Pi.single i z-select s y=h-select s y+Pi.single i z by abel,mul_left_comm]

lemma Valid.square (hw : Valid w) (f : Steps p r → ℝ) :
    (𝔼 y, density w y * f y)^2 ≤ 𝔼 y, density w y * (f y)^2 := by
  let μ : Law (Steps p r) := {
    mass := fun y => density w y / Fintype.card (Steps p r)
    nn := fun y => div_nonneg (hw.nn y) (by positivity)
    total := by rw [← sum_div,← Fintype.expect_eq_sum_div_card];exact hw.total
  }
  simpa only [μ,Law.avg,Fintype.expect_eq_sum_div_card,div_mul_eq_mul_div,sum_div] using μ.avg_sq f

lemma contract (hw : Valid w) (s : Finset (Fin r)) (P : Finset (ZMod p)) (m : Array p r) :
    massSq P (rev w s m) ≤ massSq P m := by
  apply (expect_le_expect (s:=univ) (fun h _ =>
    sum_le_sum (s:=P) fun ξ _ => hw.square (fun y => m (h-select s y) ξ))).trans
  simp only [← expect_sum_comm,← mul_sum]
  rw [expect_comm]
  have he (y : Steps p r) : (𝔼 h, ∑ ξ ∈ P, m (h-select s y) ξ ^ 2) = massSq P m :=
    Fintype.expect_equiv (Equiv.subRight (select s y)) _ _ (fun _ => rfl)
  simp_rw [← mul_expect,he]
  rw [← expect_mul,hw.total,one_mul]

#print axioms conv_insert
#print axioms contract
end BoxSmooth
end Cyclic.Orders.Flag
end
