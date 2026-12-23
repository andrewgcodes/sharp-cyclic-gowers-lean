import OrdersCoordNormalize

/-! A group-valued forward difference loses one degree on every
coordinate, without any change to the filtration weights. -/
noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Finset Sharp.Vertical
open Sharp (Z)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d e p j k : ℕ} {G : Model d} {f g : ℤ → ℝ}

lemma Lower.curve {u : ℤ → Vec d} (hu : Lower G u) : G.Curve u :=
  fun i => curveGrading.mono (Nat.sub_le _ _) (hu i)

lemma lower_delta {u : ℤ → Vec d} (hu : G.Curve u) (h : ℤ) :
    Lower G (fun n => u (n+h) - u n) := by
  intro i
  have hdeg : curveGrading.deg (G.w i - 1 + 1) (fun n => u n i) := by
    rw [Nat.sub_add_cancel (G.positive i)]
    exact hu i
  exact curve_diff hdeg h

def rightDiff (G : Model d) (u : ℤ → Vec d) (h n : ℤ) :=
  G.mul (G.inv (u n)) (u (n+h))

lemma rightDiff_mul (G : Model d) (u : ℤ → Vec d) (h n : ℤ) :
    G.mul (u n) (rightDiff G u h n) = u (n+h) := G.mul_inv_cancel _ _

lemma rightDiff_curve {u : ℤ → Vec d} (hu : G.Curve u) (h : ℤ) :
    G.Curve (rightDiff G u h) := hu.inv.mul (curve_shift hu h)

lemma rightDiff_lower {u : ℤ → Vec d} (hu : G.Curve u) (h : ℤ) :
    Lower G (rightDiff G u h) := by
  let t := rightDiff G u h
  have step (k : ℕ) : ∀ i, G.w i < k →
      curveGrading.deg (G.w i - 1) (fun n => t n i) := by
    induction k with
    | zero => exact fun _ hi => by omega
    | succ k ih =>
      intro i hi
      let v := fun n j => if G.w j < k then t n j else 0
      have hv : Lower G v := by
        intro j
        by_cases hj : G.w j < k
        · simp only [v,hj,if_true]
          exact ih j hj
        simp only [v,hj,if_false]
        exact curveGrading.const _
      have he (n : ℤ) : G.mul (u n) (v n) i - (u n i + v n i) =
          u (n+h) i - (u n i + t n i) := by
        have e := G.cross_congr (G.law i) (x := u n) (x' := u n) (y := v n) (y' := t n)
          (fun _ _ => rfl) (fun j hj => if_pos (by omega))
        exact e.trans (by rw [show G.mul (u n) (t n) = _ from rightDiff_mul G u h n])
      have hcross := cross_lower (G.law i) hu hv.curve (.inr hv)
      simp only [he] at hcross
      convert curveGrading.sub (lower_delta hu h i) hcross using 1
      funext n
      simp only [Pi.sub_apply]
      ring
  exact fun i => step (G.w i + 1) i (Nat.lt_succ_self _)

theorem Cycle.rightDiff_integral (g : Cycle G p) (n : ℤ) :
    integral (rightDiff G g.path p n) :=
  g.periodic n (n+p) (by simp)

lemma pair_curve_degree {u : ℤ → Vec d} (hu : G.Curve u) (l : Z d)
    (hl : ∀ i, G.w i ≠ k → l i = 0) :
    curveGrading.deg k (fun n => pairing l (u n)) := by
  refine curveGrading.sum (s := univ) (k := k) (f := fun i n => (l i:ℝ)*u n i) ?_
  intro i _
  by_cases hi : G.w i = k
  · subst k
    exact curveGrading.scale _ (hu i)
  simp only [hl i hi,Int.cast_zero,zero_mul]
  exact curveGrading.const _

lemma Test.degree (L : Test G) {u : ℤ → Vec d} (hu : G.Curve u) :
    curveGrading.deg L.k (fun n => pairing L.l (u n)) :=
  pair_curve_degree hu L.l L.support

lemma Test.value_shift (L : Test G) {g : ℤ → Vec d} (hg : G.Curve g) (h : ℤ) :
    L.value (fun n => g (n+h)) = L.value g := by
  rw [value,value,pairing_lead,pairing_lead]
  exact sLead_shift (L.degree hg) h

#print axioms rightDiff_lower
#print axioms Cycle.rightDiff_integral
#print axioms Test.degree
#print axioms Test.value_shift
end Cyclic.Orders.Nil.Balance
