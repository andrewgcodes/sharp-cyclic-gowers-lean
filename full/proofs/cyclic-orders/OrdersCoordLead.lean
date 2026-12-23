import OrdersCoordLeadBasic

/-! A translation does not change the highest difference. The next
difference changes linearly with the shift. Iterating this identity
gives the leading difference under every integer affine substitution. -/
noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Finset Sharp.Vertical
open Sharp (Z)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d e p j k : ℕ} {G : Model d} {f g : ℤ → ℝ}

lemma sLead_shift (hf : curveGrading.deg k f) (h : ℤ) :
    sLead k (fun n => f (n+h)) = sLead k f := by
  cases k with
  | zero =>
    obtain ⟨q,hq,he⟩ := curve_real hf
    rw [sLead,sLead,he,he]
    exact Period.uni_constant hq _ _
  | succ k =>
    rw [← sub_eq_zero,← sLead_sub]
    exact sLead_zero_of_lt (curve_diff hf h) (Nat.lt_succ_self _)

theorem sLead_diff (hf : curveGrading.deg (k+1) f) (h : ℤ) :
    sLead k (fun n => f (n+h) - f n) = (h:ℝ) * sLead (k+1) f := by
  have hs (u : ℤ) :
      sLead k (fun n => f (n+(u+1))) = sLead k (fun n => f (n+u)) + sLead (k+1) f := by
    have he := sLead_shift (curve_diff hf 1) u
    simp only [sLead_sub,add_assoc] at he
    rw [sLead,sLead_sub]
    linarith
  rw [sLead_sub]
  induction h using Int.induction_on with
  | zero => simp
  | succ h ih => rw [hs,Int.cast_add,Int.cast_one]; linarith
  | pred h ih =>
    have he := hs (-(h:ℤ)-1)
    rw [sub_add_cancel] at he
    rw [Int.cast_sub,Int.cast_one]
    linarith

theorem sLead_affine (hf : curveGrading.deg k f) (a b : ℤ) :
    sLead k (fun n => f (a+n*b)) = (b:ℝ)^k * sLead k f := by
  induction k generalizing f with
  | zero => simpa only [sLead,zero_mul,add_zero,pow_zero,one_mul,zero_add]
      using sLead_shift hf a
  | succ k ih =>
    have he := ih (curve_diff hf b)
    rw [sLead_diff hf] at he
    rw [sLead,pow_succ,mul_assoc,← he]
    simp only [add_mul,one_mul,add_assoc]

theorem lead_affine {g : ℤ → Vec d} (hg : G.Curve g) (a b : ℤ) (k : ℕ) (i : Fin d)
    (hi : G.w i = k) :
    lead k (fun n => g (a+n*b)) i = (b:ℝ)^k * lead k g i := by
  subst k
  rw [lead_apply,lead_apply]
  exact sLead_affine (f := fun n => g n i) (hg i) a b

lemma curve_shift {g : ℤ → Vec d} (hg : G.Curve g) (h : ℤ) :
    G.Curve (fun n => g (n+h)) :=
  fun i => curve_translate (f := fun n => g n i) (hg i) h

lemma first_difference (hf : curveGrading.deg 1 f) (n : ℤ) :
    f n - f 0 = (n:ℝ) * (f 1 - f 0) := by
  simpa only [sLead,zero_add] using sLead_diff (k := 0) hf n

lemma second_difference (hf : curveGrading.deg 2 f) (n h : ℤ) :
    f (n+h) - f n - f h + f 0 = (n:ℝ) * h * sLead 2 f := by
  have he := sLead_diff (k := 1) hf h
  have hh := first_difference (curve_diff hf h) n
  change f (n+h) - f n - (f (0+h) - f 0) =
    (n:ℝ) * (f (1+h) - f 1 - (f (0+h) - f 0)) at hh
  change f (0+1+h) - f (0+1) - (f (0+h) - f 0) = _ at he
  simp only [zero_add] at he hh
  rw [he,← mul_assoc] at hh
  linarith

namespace Cycle
variable (g : Cycle G p)

theorem first (n : ℤ) (i : Fin d) (hi : G.w i = 1) :
    g.path n i = (n:ℝ)*g.path 1 i := by
  have hf : curveGrading.deg 1 (fun t => g.path t i) := hi ▸ g.curve i
  simpa only [g.zero,Pi.zero_apply,sub_zero] using first_difference hf n

theorem second (n h : ℤ) (i : Fin d) (hi : G.w i = 2) :
    g.path (n+h) i - g.path n i - g.path h i = (n:ℝ)*h*lead 2 g.path i := by
  have hf : curveGrading.deg 2 (fun t => g.path t i) := hi ▸ g.curve i
  rw [lead_apply]
  simpa only [g.zero,Pi.zero_apply,add_zero] using second_difference hf n h

end Cycle
#print axioms sLead_diff
#print axioms lead_affine
#print axioms Cycle.first
#print axioms Cycle.second
end Cyclic.Orders.Nil.Balance
