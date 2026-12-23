import OrdersReturnFlagCorner
import OrdersFibreNearFourDefs

/-! Pointwise proper-term elimination for complex inputs. The test
is retained on true translated lift differences, with a uniform
average over the offsets inside the conclusion. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
namespace Removal
variable {p r m : ℕ}

open NearFour
lemma expand_sub (T : Tensor r m) (a b : Fin r → Vec m) :
    T (a-b) = ∑ w : Word r, ((-1:ℝ)^(r-w.card)) • T (w.piecewise a b) := by
  rw [sub_eq_add_neg,T.map_add_univ]
  refine sum_congr rfl fun w _ => ?_
  have he : w.piecewise a (-b) = wᶜ.piecewise
      (fun i => (-1:ℝ) • (w.piecewise a b i)) (w.piecewise a b) := by
    funext i
    by_cases hi : i ∈ w <;> simp [hi]
  rw [he,T.map_piecewise_smul,prod_const,card_compl,Fintype.card_fin]

lemma shift_eq (s h : X p r) (z : Fin r → ZMod p → Vec m) (w : Word r) :
    (fun i => z i (masked s h w i)) =
      w.piecewise (fun i => z i (s i+h i)) (fun i => z i (s i)) := by
  funext i
  by_cases hi : i ∈ w <;> simp [masked,hi]

lemma exp_twist (n : ℕ) (x : ℝ) :
    twist n (e (-x)) = e (-((-1:ℝ)^n*x)) := by
  induction n with
  | zero => simp [twist]
  | succ n ih =>
    rw [twist_succ,ih,← e_neg,pow_succ]
    congr 1
    ring

lemma negative_sum {ι : Type} (S : Finset ι) (f : ι → ℝ) :
    e (-(∑ i ∈ S, f i)) = ∏ i ∈ S, e (-f i) := by
  induction S using Finset.induction_on with
  | empty => simp [Gowers.e]
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi,neg_add,phase_sum,ih]

lemma phase_tensor (s h : X p r) (T : Tensor r m) (l : Vec m)
    (z : Fin r → ZMod p → Vec m) :
    phaseDiff (fun h => e (-T (fun i => z i (h i)) l)) s h =
      e (-T (fun i => z i (s i+h i) - z i (s i)) l) := by
  let a := fun i => z i (s i+h i)
  let b := fun i => z i (s i)
  change _ = e (-T (a-b) l)
  rw [expand_sub,LinearMap.sum_apply,negative_sum]
  refine prod_congr rfl fun w _ => ?_
  rw [exp_twist,LinearMap.smul_apply,smul_eq_mul,shift_eq]

end Removal

open NearFour Removal
variable {p r m : ℕ} [NeZero p]

theorem remove_proper_norm (hr : 1 ≤ r) (F : ZMod p → ℂ) (hf : Bdd F)
    (V : X p r → Vec m →ₗ[ℝ] ℝ) (l : Vec m) (T : Tensor r m) (z : Fin r → ZMod p → Vec m)
    (b : Fin r → X p r → ℝ)
    (hv : ∀ h, V h l = T (fun i => z i (h i)) l + ∑ i, b i h)
    (hb : ∀ i h a, b i (Function.update h i a) = b i h) :
    ‖𝔼 h, avg F h * e (-V h l)‖^(2^r) ≤ 𝔼 s : X p r,
      (𝔼 h : X p r, avg F h * e (-T (fun i => z i (s i+h i) - z i (s i)) l)).re := by
  have h := Removal.remove hr (fun _ => F) (fun _ => hf)
    (fun h => e (-T (fun i => z i (h i)) l))
    (fun i h => e (-b i h))
    (fun _ _ => (Control.Period.phase_norm _).le)
    (fun i h a => by rw [hb])
  simp only [phase_tensor] at h
  apply le_trans _ h
  simp only [avg,der,hv,neg_add,phase_sum,negative_sum,expect_mul]
  exact le_rfl

theorem remove_proper (hr : 1 ≤ r) (F : ZMod p → ℂ) (hf : Bdd F)
    (V : X p r → Vec m →ₗ[ℝ] ℝ) (l : Vec m) (T : Tensor r m) (z : Fin r → ZMod p → Vec m)
    (b : Fin r → X p r → ℝ)
    (hv : ∀ h, V h l = T (fun i => z i (h i)) l + ∑ i, b i h)
    (hb : ∀ i h a, b i (Function.update h i a) = b i h) :
    |(𝔼 h, avg F h * e (-V h l)).re|^(2^r) ≤ 𝔼 s : X p r,
      (𝔼 h : X p r, avg F h * e (-T (fun i => z i (s i+h i) - z i (s i)) l)).re :=
  (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _).trans
    (remove_proper_norm hr F hf V l T z b hv hb)

#print axioms remove_proper_norm
#print axioms remove_proper
end Cyclic.Orders.Flag
end
