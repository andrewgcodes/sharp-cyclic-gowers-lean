import SharpCoordIrrational
import OrdersCoordExp
import OrdersCoordLowerDefs

/-! In every filtration step, integral endpoints give exact cycles through the global
exponential chart. Rounding a single irrational velocity supplies one
sequence avoiding every fixed nonzero horizontal test. -/
noncomputable section
namespace Cyclic.Orders.Nil.Lower
open Balance
open Sharp (Z)
open Sharp.Vertical (pairing)
open Sharp.Obstruction (approx approx_integral exists_irrational approx_avoid)
open scoped Classical
set_option autoImplicit false
variable {d p : ℕ} {G : Model d}

lemma log_weight_one (G : Model d) (x : Vec d) (i : Fin d) (hi : G.w i = 1) :
    G.log x i = x i := by
  have h : G.Agree 1 x 0 := G.level_one x
  simpa only [G.log_zero,Pi.zero_apply,sub_zero] using G.log_diff h i hi.le

lemma exp_weight_one (G : Model d) (x : Vec d) (i : Fin d) (hi : G.w i = 1) :
    G.exp x i = x i :=
  (log_weight_one G (G.exp x) i hi).symm.trans (congrFun (G.log_exp x) i)

lemma periodic_of_step {f : ℤ → Vec d} (h : ∀ n, G.EquivMod (f n) (f (n+p))) (x y : ℤ)
    (he : (x:ZMod p) = (y:ZMod p)) : G.EquivMod (f x) (f y) := by
  have hmul (k : ℤ) : G.EquivMod (f x) (f (x + (p:ℤ)*k)) := by
    induction k using Int.induction_on with
    | zero => simpa using Model.EquivMod.refl (G := G) (f x)
    | succ k ih =>
      rw [mul_add,mul_one,← add_assoc]
      exact ih.trans (h _)
    | pred k ih =>
      rw [mul_sub,mul_one,← add_sub_assoc]
      exact ih.trans (by simpa only [sub_add_cancel] using
        (h (x + (p:ℤ)*(-(k:ℤ)) - (p:ℤ))).symm)
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub x y p).mp he
  simpa only [← hk,add_sub_cancel] using hmul k

def ray (G : Model d) (p : ℕ) (m : Vec d) (n : ℤ) : Vec d :=
  G.exp ((n:ℝ) • ((p:ℝ)⁻¹ • G.log m))

theorem ray_curve (G : Model d) (p : ℕ) (m : Vec d) : G.Curve (ray G p m) := by
  intro i
  obtain ⟨q,hq,he⟩ := G.exp_degree ((p:ℝ)⁻¹ • G.log m) i
  exact ⟨q,hq,fun n => he n⟩

theorem ray_step (G : Model d) (p : ℕ) [NeZero p] (m : Vec d) (n : ℤ) :
    ray G p m (n+p) = G.mul (ray G p m n) m := by
  have hp : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [ray,Int.cast_add,Int.cast_natCast,G.exp_line,smul_inv_smul₀ hp,G.exp_log]
  rfl

def cycleTo (G : Model d) (p : ℕ) [NeZero p] (m : Vec d) (hm : integral m) : Cycle G p where
  path := ray G p m
  curve := ray_curve G p m
  zero := by simp [ray]
  periodic := periodic_of_step (fun n => by rw [ray_step]; exact G.equiv_mul hm _)

theorem cycleTo_horizontal (G : Model d) (p : ℕ) [NeZero p] (m : Vec d) (hm : integral m)
    (l : Z d) (hl : Horizontal G l) :
    pairing l ((cycleTo G p m hm).path 1) = pairing l ((p:ℝ)⁻¹ • m) := by
  change pairing l (ray G p m 1) = _
  rw [ray,Int.cast_one,one_smul]
  simp only [pairing,LinearMap.coe_mk,AddHom.coe_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : G.w i = 1
  · rw [exp_weight_one G _ _ hi,Pi.smul_apply,log_weight_one G _ _ hi,Pi.smul_apply]
  simp [hl.2 i hi]

def approxCycle (G : Model d) (x : Vec d) (p : ℕ) [NeZero p] : Cycle G p :=
  cycleTo G p (approx x p) (approx_integral x p)

theorem free_all_periods (G : Model d) :
    ∃ u : ∀ p : ℕ, [NeZero p] → Cycle G p, ∀ l, Horizontal G l →
      ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], P ≤ p →
        ¬∃ z : ℤ, pairing l ((u p).path 1) = z := by
  obtain ⟨x,hx⟩ := exists_irrational d
  refine ⟨fun p _ => approxCycle G x p,fun l hl => ?_⟩
  obtain ⟨P,hP⟩ := approx_avoid (hx l hl.1)
  refine ⟨P,fun p _ hp => ?_⟩
  simp only [approxCycle,cycleTo_horizontal G p _ _ l hl]
  exact hP p hp

theorem free_cycles (G : Model d) : ∃ u, Free (G := G) u := by
  obtain ⟨u,hu⟩ := free_all_periods G
  refine ⟨u,fun l hl => ?_⟩
  obtain ⟨P,hP⟩ := hu l hl
  exact ⟨P,fun p _ _ hp => hP p hp⟩

#print axioms ray_curve
#print axioms ray_step
#print axioms cycleTo_horizontal
#print axioms free_all_periods
#print axioms free_cycles
end Cyclic.Orders.Nil.Lower
