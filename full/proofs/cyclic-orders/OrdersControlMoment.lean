import OrdersDenomDefs

/-!
# Passing scalar estimates to a Euclidean displacement

The same orthonormal basis computes both traces, so the scalar gap
sums without losses. Cauchy–Schwarz in the basis gives the square of
the dimension in the fourth-moment bound.
-/
noncomputable section
namespace Cyclic.Orders.Geometric
open Finset
open scoped Classical RealInnerProductSpace
set_option autoImplicit false
variable {Ω ι E : Type} [Fintype Ω] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m R : ℕ}

lemma parseval (b : OrthonormalBasis ι ℝ E) (x : E) :
    ∑ i, ⟪b i,x⟫^2 = ‖x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← b.sum_inner_mul_inner x x]
  exact sum_congr rfl fun i _ => by rw [real_inner_comm x (b i),sq]

lemma fourth_sum (b : OrthonormalBasis ι ℝ E) (x : E) :
    ‖x‖^4 ≤ (Fintype.card ι:ℝ) * ∑ i, ⟪b i,x⟫^4 := by
  have hh := sum_mul_sq_le_sq_mul_sq univ
    (fun _ : ι => (1:ℝ)) (fun i => ⟪b i,x⟫^2)
  simpa only [one_mul,one_pow,parseval,sum_const,card_univ,nsmul_eq_mul,mul_one,
    ← pow_mul,show 2*2 = (4:ℕ) from rfl] using hh

omit [InnerProductSpace ℝ E] in
lemma sub_fourth (x y : E) : ‖y-x‖^4 ≤ 8*(‖x‖^4 + ‖y‖^4) := by
  have h₁ : ‖y-x‖^2 ≤ 2*(‖x‖^2+‖y‖^2) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le y x) 2).trans
      (by nlinarith [sq_nonneg (‖x‖-‖y‖)])
  have h₂ := pow_le_pow_left₀ (sq_nonneg _) h₁ 2
  nlinarith only [h₂,sq_nonneg (‖x‖^2-‖y‖^2)]

variable (ν : Law Ω)

lemma norm_second (b : OrthonormalBasis ι ℝ E) (f : Ω → E) :
    ν.avg (fun ω => ‖f ω‖^2) = ∑ a, ν.avg (fun ω => ⟪b a,f ω⟫^2) := by
  rw [← ν.avg_sum]
  exact ν.avg_congr fun ω _ => (parseval _ _).symm

lemma norm_fourth (f : Ω → WhiteSpace R) {K : ℝ}
    (hf : ∀ v, ‖v‖ = 1 → ν.avg (fun ω => ⟪v,f ω⟫^4) ≤ K) :
    ν.avg (fun ω => ‖f ω‖^4) ≤ K * (R:ℝ)^2 := by
  let b := EuclideanSpace.basisFun (Fin R) ℝ
  have h := ν.avg_mono (fun ω _ => fourth_sum b (f ω))
  rw [ν.avg_smul,ν.avg_sum,Fintype.card_fin] at h
  refine h.trans ?_
  have ht := sum_le_sum (s := univ) (fun a _ => hf (b a) (b.norm_eq_one a))
  refine (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg R)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

lemma diff_fourth (f g : Ω → WhiteSpace R) {K : ℝ}
    (hf : ∀ v, ‖v‖ = 1 → ν.avg (fun ω => ⟪v,f ω⟫^4) ≤ K)
    (hg : ∀ v, ‖v‖ = 1 → ν.avg (fun ω => ⟪v,g ω⟫^4) ≤ K) :
    ν.avg (fun ω => ‖g ω - f ω‖^4) ≤ 16*K * (R:ℝ)^2 := by
  have h := ν.avg_mono (fun ω _ => sub_fourth (f ω) (g ω))
  rw [ν.avg_smul,ν.avg_add] at h
  linarith only [h,norm_fourth ν f hf,norm_fourth ν g hg]

lemma large_trace (hm : 2 ≤ m) (Z : Fin m → Ω → WhiteSpace R)
    (ht : (∑ i, ν.avg (fun ω => ‖Z i ω‖^2)) = (m:ℝ)*R) :
    ∃ i j : Fin m, i ≠ j ∧ (R:ℝ) ≤ ν.avg (fun ω => ‖Z i ω‖^2) := by
  have hne : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  have he : (∑ _ : Fin m, (R:ℝ)) ≤ ∑ i, ν.avg (fun ω => ‖Z i ω‖^2) := by
    rw [ht,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le hne he
  obtain ⟨j,hj⟩ := Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin];omega : 1 < Fintype.card (Fin m)) i
  exact ⟨i,j,hj.symm,hi⟩

lemma diff_second (f g : Ω → WhiteSpace R) {δ : ℝ} (hδ : 0 < δ)
    (ht : (R:ℝ) ≤ ν.avg (fun ω => ‖f ω‖^2))
    (hg : ∀ v : WhiteSpace R,
      δ * (ν.avg (fun ω => ⟪v,f ω⟫^2) + ν.avg (fun ω => ⟪v,g ω⟫^2)) ≤
        ν.avg (fun ω => (⟪v,f ω⟫ - ⟪v,g ω⟫)^2)) :
    δ * R ≤ ν.avg (fun ω => ‖g ω - f ω‖^2) := by
  let b := EuclideanSpace.basisFun (Fin R) ℝ
  have h := sum_le_sum (s := univ) (fun i _ => hg (b i))
  rw [← mul_sum,sum_add_distrib,← norm_second ν b f,← norm_second ν b g] at h
  have hp := ν.le_avg (fun ω _ => sq_nonneg ‖g ω‖)
  refine (mul_le_mul_of_nonneg_left (ht.trans (le_add_of_nonneg_right hp)) hδ.le).trans
    (h.trans_eq ?_)
  rw [norm_second ν b (fun ω => g ω - f ω)]
  apply sum_congr rfl
  intro i _
  exact ν.avg_congr fun ω _ => by rw [inner_sub_right,sub_sq_comm]

#print axioms diff_fourth
#print axioms large_trace
#print axioms diff_second
end Cyclic.Orders.Geometric
