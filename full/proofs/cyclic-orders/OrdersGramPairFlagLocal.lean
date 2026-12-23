import OrdersGramPairExactFour

/-! Attach a complex amplitude to the constant-amplitude reflected
Gram comparison. Both products use the same order of the two factors. -/
noncomputable section
namespace Cyclic.Orders.Flag.Gram
open Finset Gowers NearFour NearFour.Exact
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

open GramPair (Bil mul_bdd skew)
variable {p m d : ℕ}

def pos (γ : Fin m → ZMod p) (B : Bil m) (b : ZMod p → Vec m) (guard g : ZMod p → ℂ)
    (t a : ZMod p) : ℂ :=
  GramPair.forward γ B b guard (fun _ => 1) t a * g (a+t)

def neg (γ : Fin m → ZMod p) (B : Bil m) (b : ZMod p → Vec m) (guard g : ZMod p → ℂ)
    (t a : ZMod p) : ℂ :=
  GramPair.reflected γ B b guard (fun _ => 1) t a * g (a-t)

variable {γ : Fin m → ZMod p} {χ : Fin d → ZMod p} {B : Bil m}
  {b : ZMod p → Vec m} {guard g : ZMod p → ℂ}

lemma pos_bound (hc : Bdd guard) (hg : Bdd g) (t a : ZMod p) :
    ‖pos γ B b guard g t a‖ ≤ 1 := by
  apply mul_bdd _ (hg _)
  simpa only [GramPair.forward,Complex.ofReal_one,mul_one] using
    mul_bdd (hc a) (GramPair.exp_unit (-B (Test.vec γ t) (b a))).le

lemma neg_bound (hc : Bdd guard) (hg : Bdd g) (t a : ZMod p) :
    ‖neg γ B b guard g t a‖ ≤ 1 := by
  apply mul_bdd _ (hg _)
  simpa only [GramPair.reflected,Complex.ofReal_one,mul_one] using
    mul_bdd (hc a) (GramPair.exp_unit
      (B (Test.vec γ t) (b a) - B (Test.vec γ t) (Test.vec γ t))).le

lemma pointwise {M : ℝ} (hb : Stable M b guard)
    (hc : ∀ h, Congruent γ h (b h)) (hg : Bdd g) (a t v : ZMod p) :
    ‖pos γ B b guard g t a * conj (pos γ B b guard g v a) -
      skew γ B t v * (neg γ B b guard g v (a+t+v) *
        conj (neg γ B b guard g t (a+t+v)))‖ ≤
      3*(M*‖Test.vec γ t + Test.vec γ v‖) := by
  have h := GramPair.pointwise B hb hc (g := fun _ => 1) (fun _ => by norm_num) a t v
  apply le_trans _ (le_trans (mul_le_of_le_one_right (norm_nonneg _) (mul_bdd (hg (a+t))
    (show ‖conj (g (a+v))‖ ≤ 1 by rw [Complex.norm_conj]; exact hg _))) h)
  rw [← norm_mul]
  apply le_of_eq
  congr 1
  unfold pos neg
  rw [add_sub_cancel_right,show a+t+v-t = a+v by abel,map_mul,map_mul]
  ring

theorem local_gram [NeZero p] (B : Bil m) {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hb : Stable M b guard) (hc : ∀ h, Congruent γ h (b h)) (hg : Bdd g)
    {t v : ZMod p} (ht : Bohr (Fin.append γ χ) δ t) (hv : Bohr (Fin.append γ χ) δ v) :
    ‖GramPair.pair (pos γ B b guard g t) (pos γ B b guard g v) -
      skew γ B t v * GramPair.pair (neg γ B b guard g v) (neg γ B b guard g t)‖ ≤
      6*(M*δ) := by
  have hne := (norm_add_le _ _).trans
    (add_le_add (GramPair.vec_norm hδ ht) (GramPair.vec_norm hδ hv))
  have hr : 3*(M*‖Test.vec γ t + Test.vec γ v‖) ≤ 6*(M*δ) := by
    linarith [mul_le_mul_of_nonneg_left hne hM]
  unfold GramPair.pair
  conv_lhs =>
    arg 1
    rhs
    arg 2
    rw [← expect_translate (t+v)]
  rw [mul_expect,← expect_sub_distrib]
  refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty fun a _ => ?_)
  rw [add_comm (t+v) a,← add_assoc]
  exact (pointwise hb hc hg a t v).trans hr

#print axioms local_gram
end Cyclic.Orders.Flag.Gram
end
