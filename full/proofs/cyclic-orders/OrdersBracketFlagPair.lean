import GowersPrime

/-! Diagonal rescaling for complex spectra. Orthogonality pairs
opposite frequencies, so the sign in the first spectral mass must
be retained, even in odd dimension. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r l m : ℕ}

namespace Diag

variable [NeZero p]

def mass (f : ZMod p → ℂ) (a : ZMod p) : ℝ := ‖hat f a‖^2

lemma nonneg (f : ZMod p → ℂ) (a : ZMod p) : 0 ≤ mass f a := sq_nonneg _

def pair (f g : ZMod p → ℂ) (c : ZMod p) :=
  ∑ a, mass f (-(c*a)) * mass g a

lemma pair_nn (f g : ZMod p → ℂ) (c : ZMod p) : 0 ≤ pair f g c :=
  sum_nonneg fun _ _ => mul_nonneg (nonneg _ _) (nonneg _ _)

lemma autocorr_chi (f : ZMod p → ℂ) (a : ZMod p) :
    (𝔼 t, autocorr f t * chi a t) = (mass f (-a):ℂ) := by
  simpa only [hat,chi_neg_left,starRingEnd_apply,star_star,mass] using hat_autocorr f (-a)

lemma pair_eq (f g : ZMod p → ℂ) (c : ZMod p) :
    (𝔼 t, autocorr f t * autocorr g (c*t)) = (pair f g c : ℂ) := by
  have hg (t : ZMod p) :
      autocorr g (c*t) = ∑ a, (mass g a:ℂ) * chi (c*a) t := by
    rw [autocorr_expansion]
    refine sum_congr rfl fun a _ => ?_
    rw [chi,chi,← mul_assoc,mul_comm a c]
    rfl
  have hm (a t : ZMod p) : autocorr f t * ((mass g a:ℂ)*chi (c*a) t) =
      autocorr f t * chi (c*a) t * (mass g a:ℂ) := by ring
  simp only [pair,Complex.ofReal_sum,Complex.ofReal_mul,hg,mul_sum,hm,expect_sum_comm,
    ← expect_mul,autocorr_chi]

def pairPower (f g : ZMod p → ℂ) (k : ZMod p) (l : ℕ) :=
  ∑ a : Fin l → ZMod p, mass f (-(k * ∑ j, a j)) * ∏ j, mass g (a j)

lemma autocorr_power (g : ZMod p → ℂ) (k t : ZMod p) (l : ℕ) :
    autocorr g (k*t)^l =
      ∑ a : Fin l → ZMod p, chi (k * ∑ j, a j) t * ↑(∏ j, mass g (a j)) := by
  rw [autocorr_expansion,Fintype.sum_pow]
  refine sum_congr rfl fun a _ => ?_
  rw [prod_mul_distrib,chi_aggregate,Complex.ofReal_prod,mul_comm]
  rfl

lemma pairPower_eq (f g : ZMod p → ℂ) (k : ZMod p) (l : ℕ) :
    (𝔼 t, autocorr f t * autocorr g (k*t)^l) = (pairPower f g k l:ℂ) := by
  simp only [pairPower,Complex.ofReal_sum,Complex.ofReal_mul,autocorr_power,
    mul_sum,← mul_assoc,expect_sum_comm,← expect_mul,autocorr_chi]

theorem rescale [Fact (Nat.Prime p)] {f : ZMod p → ℂ} (hf : Bdd f)
    (g : ZMod p → ℂ) {c k : ZMod p} (hc : c ≠ 0) (hl : 0 < l) (hk : k*l = c) :
    pair f g c ^ l ≤ pairPower f g k l := by
  have hm : (∑ a, mass f (-(c*a))) ≤ 1 := by
    apply le_trans _ (spectrum_mass hf)
    exact le_of_eq (Fintype.sum_equiv
      ((Equiv.mulLeft₀ c hc).trans (Equiv.neg _)) _ _ (fun _ => rfl))
  apply le_trans (weighted_power (fun a => mass f (-(c*a))) (mass g)
    (fun _ => nonneg _ _) hm (nonneg _) hl)
  let D : ZMod p → Fin l → ZMod p := fun a _ => a
  have hinj : Function.Injective D := fun _ _ he => congrFun he ⟨0,hl⟩
  let F := fun a : Fin l → ZMod p => mass f (-(k * ∑ j, a j)) * ∏ j, mass g (a j)
  calc
    _ = ∑ a ∈ univ.image D, F a := by
      rw [sum_image hinj.injOn]
      simp only [F,D,prod_const,card_univ,Fintype.card_fin,sum_const,nsmul_eq_mul,
        ← mul_assoc k,hk]
    _ ≤ ∑ a, F a := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
      mul_nonneg (nonneg _ _) (prod_nonneg fun _ _ => nonneg _ _)

def translates (f : ZMod p → ℂ) (v : Fin l → ZMod p) (x : ZMod p) :=
  ∏ j, f (x + v j)

lemma avg_translates (f : ZMod p → ℂ) (l : ℕ) (t : ZMod p) :
    (𝔼 v : Fin l → ZMod p, autocorr (translates f v) t) = autocorr f t ^ l := by
  have he (x : ZMod p) :
      (𝔼 v : Fin l → ZMod p, conj (translates f v x) * translates f v (x+t)) =
        autocorr f t ^ l := by
    have h : (𝔼 y, conj (f (x+y)) * f (x+y+t)) = autocorr f t :=
      Fintype.expect_equiv (Equiv.addLeft x) _ _ fun _ => rfl
    rw [← h,expect_pow,Fintype.piFinset_univ]
    simp only [translates,map_prod,prod_mul_distrib,add_right_comm x t]
  unfold autocorr
  rw [expect_comm]
  exact (expect_congr rfl (fun x _ => he x)).trans (Fintype.expect_const _)

theorem pair_shift [Fact (Nat.Prime p)] {f : ZMod p → ℂ} (hf : Bdd f)
    (g : ZMod p → ℂ) {c k : ZMod p} (hc : c ≠ 0) (hl : 0 < l) (hk : k*l = c) :
    pair f g c ^ l ≤ 𝔼 v : Fin l → ZMod p, pair f (translates g v) k := by
  apply (rescale hf g hc hl hk).trans_eq
  apply Complex.ofReal_inj.mp
  rw [← pairPower_eq,Complex.ofReal_expect]
  simp only [← pair_eq]
  rw [expect_comm (f := fun v : Fin l → ZMod p => fun t =>
    autocorr f t * autocorr (translates g v) (k*t))]
  simp only [← mul_expect,avg_translates]

#print axioms pair_eq
#print axioms pair_shift
end Diag
end Cyclic.Orders.Flag
end
