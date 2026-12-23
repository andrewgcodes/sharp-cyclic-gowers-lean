import OrdersWeylGridAverage
import OrdersWeylGridBlock
import OrdersFibreExactFourCenter
import OrdersGowersExactFourGoal

/-! Local linearity on the active tuple and cancellation of the unary
factors in the translated bilinear test. In a larger ambient dimension,
the passive positions still constrain every kernel translation. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.WeylGrid
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

open Denom.Scalar (phase phase_add norm_phase)
open Test (vec)

variable {p m r n L I J : ℕ} [NeZero p] {γ : Fin m → ZMod p} {χ : Fin r → ZMod p}
    {s t u x y : ZMod p} {ρ σ ζ : ℝ}

lemma smaller {a b : ℕ} (h : a ≤ b) : eps b ≤ eps a :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

lemma tight (hL : 2 ≤ L) : eps L ≤ 1/4 :=
  (smaller hL).trans_eq (by norm_num [eps])

omit [NeZero p] in
lemma scaled (i : Fin I) {x : ℝ} (h : |x| ≤ ρ) (hr : (I:ℝ)*ρ ≤ eps L) :
    |(i.val:ℝ) * x| ≤ eps L := by
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact (mul_le_mul (Nat.cast_le.mpr i.isLt.le) h (abs_nonneg _) (Nat.cast_nonneg _)).trans hr

lemma step (hL : 2 ≤ L) {a : ZMod p} (i : Fin I) (ht : |center (a*t)| ≤ ρ)
    (hr : (I:ℝ)*ρ ≤ eps L) :
    center (a * (i.val • t)) = (i.val:ℝ)*center (a*t) := by
  rw [mul_smul_comm]
  exact center_nsmul _ _ ((scaled i ht hr).trans_lt ((tight hL).trans_lt (by norm_num)))

lemma shift_small (hL : 2 ≤ L) (ht : Bohr (Fin.append γ χ) ρ t)
    (hr : (I:ℝ)*ρ ≤ eps L) (i : Fin I) :
    Bohr (Fin.append γ χ) (eps L) (i.val • t) := by
  intro k
  rw [step hL i (ht k) hr]
  exact scaled i (ht k) hr

lemma shift_vec (hL : 2 ≤ L) (hn : 3 ≤ n) (hx : Bohr (Fin.append γ χ) (eps n) x)
    (ht : Bohr (Fin.append γ χ) ρ t) (hr : (I:ℝ)*ρ ≤ eps L) (i : Fin I) :
    vec γ (x+i.val • t) = vec γ x + (i.val:ℝ) • vec γ t := by
  funext k
  have hx' : |center (γ k*x)| ≤ eps n := by
    simpa only [Fin.append_left] using hx (k.castAdd r)
  have ht' : |center (γ k*t)| ≤ ρ := by
    simpa only [Fin.append_left] using ht (k.castAdd r)
  have ha : |center (γ k*x) + center (γ k*(i.val • t))| < 1/2 := by
    rw [step hL i ht' hr]
    apply (abs_add_le _ _).trans_lt
    apply (add_le_add (hx'.trans (smaller hn)) ((scaled i ht' hr).trans (tight hL))).trans_lt
    norm_num [eps]
  simp only [vec,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,center_add ha,step hL i ht' hr]

abbrev Bil (m : ℕ) := Vec m →ₗ[ℝ] Vec m →ₗ[ℝ] ℝ

def integrand (γ : Fin m → ZMod p) (A : Bil m) (c d : ZMod p → ℂ)
    (x y : ZMod p) : ℂ := c x * d y * e (A (vec γ x) (vec γ y))

omit [NeZero p] in
lemma integrand_unit (γ : Fin m → ZMod p) (A : Bil m) (c d : ZMod p → ℂ)
    (hc : ∀ x, ‖c x‖ ≤ 1) (hd : ∀ y, ‖d y‖ ≤ 1) (x y : ZMod p) :
    ‖integrand γ A c d x y‖ ≤ 1 := by
  rw [integrand,norm_mul,norm_mul,phase_eq,norm_phase,mul_one]
  exact mul_le_one₀ (hc _) (norm_nonneg _) (hd _)

lemma expand (A : Bil m) (X Y T U : Vec m) (i j : ℝ) :
    A (X + i • T) (Y + j • U) =
    (A X Y + i * A T Y) + j * A X U + i * (j * A T U) := by
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

lemma unary (c : ℂ) (hc : ‖c‖ ≤ 1) (x : ℝ) : ‖c * phase x‖ ≤ 1 := by
  rwa [norm_mul,norm_phase,mul_one]

theorem translated_bound [NeZero I] [NeZero J] (hL : 2 ≤ L) (hn : 3 ≤ n)
    (A : Bil m) (c d : ZMod p → ℂ) (hc : ∀ x, ‖c x‖ ≤ 1) (hd : ∀ y, ‖d y‖ ≤ 1)
    (ht : Bohr (Fin.append γ χ) ρ t) (hu : Bohr (Fin.append γ χ) σ u)
    (hρ : (I:ℝ)*ρ ≤ eps L) (hσ : (J:ℝ)*σ ≤ eps L)
    (hζ : 0 < ζ) (hIJ : (J:ℝ) ≤ I*ζ) (hfar : ¬Near J ζ (A (vec γ t) (vec γ u)))
    (hx : Bohr (Fin.append γ χ) (eps n) x) (hy : Bohr (Fin.append γ χ) (eps n) y) :
    ‖grid (fun i : Fin I => i.val • t) (fun j : Fin J => j.val • u) (integrand γ A c d) x y‖^2
      ≤ 2/(J:ℝ) := by
  let a : Fin I → ℂ := fun i => c (x+i.val • t) *
    phase (A (vec γ x) (vec γ y) + i.val * A (vec γ t) (vec γ y))
  let b : Fin J → ℂ := fun j => d (y+j.val • u) * phase (j.val * A (vec γ x) (vec γ u))
  apply le_trans _ (block_bound a b (fun i => unary _ (hc _) _) (fun j => unary _ (hd _) _)
    hζ hIJ hfar)
  apply le_of_eq
  congr 2
  refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => ?_
  rw [integrand,shift_vec hL hn hx ht hρ i,shift_vec hL hn hy hu hσ j,expand,phase_eq,phase_eq,
    phase_add,phase_add]
  unfold a b
  ring

#print axioms translated_bound
end Cyclic.Orders.NearFour.Exact.WeylGrid
end
