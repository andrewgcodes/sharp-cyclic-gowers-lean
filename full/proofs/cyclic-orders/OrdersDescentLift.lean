import OrdersControlBinomial
import CoordLift

/-! Integer lifts of polynomial maps to quotients at arbitrary step. At
time k the difference is integral below level k. Correct the remaining
coordinates by the kth binomial polynomial, preserving earlier times. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open Finset
set_option autoImplicit false
variable {a d k : ℕ} {G : Model d}

lemma correction_curve {x : Vec d} (hx : G.level k x) :
    G.Curve (fun n : ℤ => Period.bin k n • x) := by
  intro i
  change curveGrading.deg (G.w i) (fun n : ℤ => Period.bin k n * x i)
  by_cases h : G.w i < k
  · simp [hx i h]
    exact curveGrading.const 0
  have hX : curveGrading.deg 1 (fun n : ℤ => (n : ℝ)) :=
    ⟨_root_.Polynomial.X, by simp, by simp⟩
  have h' := curveGrading.mono (le_of_not_gt h) (Period.bin_deg _ hX k)
  simpa only [mul_comm (x i)] using curveGrading.scale (x i) h'

lemma Cube.integral_last {c : Vertex a → Vec d} (hc : G.Cube c)
    (hi : ∀ t, t ≠ univ → integral (c t)) (i : Fin d) (h : G.w i < a) :
    ∃ n : ℤ, c univ i = n :=
  (hc.boolPoly i).integral_last h (fun t ht => hi t ht i)

/-- A representative with exactly vanishing low coordinates, from
integrality of those coordinates alone. -/
lemma clear_low (G : Model d) {x : Vec d}
    (hx : ∀ i, G.w i < k → ∃ n : ℤ, x i = n) :
    ∃ y, G.level k y ∧ G.EquivMod y x := by
  let b : Vec d := fun i => if G.w i < k then x i else 0
  have hb : integral b := by
    intro i
    by_cases hi : G.w i < k
    · simpa only [b,if_pos hi] using hx i hi
    exact ⟨0, by simp [b,hi]⟩
  refine ⟨G.mul x (G.inv b), ?_, (G.equiv_mul (G.inv_integral hb) x).symm⟩
  have h : G.Agree k x b := fun i hi => by simp [b,hi]
  have he := G.mul_agree h (y := G.inv b) (y' := G.inv b) (fun _ _ => rfl)
  rw [G.mul_inv] at he
  exact he

lemma Polynomial.next {p q : ℤ → Vec d} (hp : G.Polynomial p) (hq : G.Curve q)
    (x h : ℤ) (he : ∀ j : ℕ, j < k → G.EquivMod (q (x + j*h)) (p (x + j*h))) :
    ∃ y, G.level k y ∧ G.EquivMod (G.mul (q (x + k*h)) y) (p (x + k*h)) := by
  let u : Fin k → ℤ := fun _ => h
  obtain ⟨c,hc,hcp⟩ := hp k x u
  have ha (s : Vertex k) : affine x u s = x + s.card * h := by
    simp [affine,u]
  have ha' : affine x u univ = x + k*h := by simp [ha]
  have hd := (hq.cube x u).inv.mul hc
  have hi : ∀ t : Vertex k, t ≠ univ → integral (G.mul (G.inv (q (affine x u t))) (c t)) := by
    intro t ht
    have hk : t.card < k := by
      simpa using card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ t,ht⟩)
    have hq' : G.EquivMod (q (affine x u t)) (p (affine x u t)) := by
      rw [ha]
      exact he _ hk
    exact hq'.trans (hcp t).symm
  obtain ⟨y,hy,hy'⟩ := G.clear_low (hd.integral_last hi)
  have hfin := (hy'.mul_left (q (affine x u univ)))
  rw [G.mul_inv_cancel] at hfin
  refine ⟨y,hy,?_⟩
  simpa only [ha'] using hfin.trans (hcp univ)

lemma Polynomial.interpolate {p : ℤ → Vec d} (hp : G.Polynomial p) (k : ℕ) :
    ∃ q, G.Curve q ∧ ∀ j : ℕ, j < k → G.EquivMod (q j) (p j) := by
  induction k with
  | zero => exact ⟨_,G.curve_const 0,fun _ h => by omega⟩
  | succ k ih =>
    obtain ⟨q,hq,he⟩ := ih
    obtain ⟨y,hy,he'⟩ := hp.next (k := k) hq 0 1 (by simpa using he)
    refine ⟨_,hq.mul (correction_curve hy),fun j hj => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with e|e
    · subst j
      simpa [Int.cast_natCast, Period.bin_nat] using he'
    simpa [Int.cast_natCast, Period.bin_nat,Nat.choose_eq_zero_of_lt e] using he j e

lemma Polynomial.complete {p q : ℤ → Vec d} (hp : G.Polynomial p) (hq : G.Curve q)
    (x h : ℤ) (he : ∀ j : ℕ, j < G.step+1 → G.EquivMod (q (x + j*h)) (p (x + j*h))) :
    G.EquivMod (q (x + (G.step+1:ℕ)*h)) (p (x + (G.step+1:ℕ)*h)) := by
  obtain ⟨y,hy,he'⟩ := hp.next hq x h he
  simpa [G.level_end hy] using he'

/-- Any initial block of length step plus one determines the polynomial orbit. -/
lemma Polynomial.unique {p q : ℤ → Vec d} (hp : G.Polynomial p) (hq : G.Curve q)
    (he : ∀ j : ℕ, j < G.step+1 → G.EquivMod (q j) (p j)) (n : ℤ) :
    G.EquivMod (q n) (p n) := by
  suffices ∀ m : ℕ, ∀ t : ℤ, (2*t-G.step).natAbs = m → G.EquivMod (q t) (p t) from
    this _ n rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro t ht
    by_cases h : t < 0
    · have h' := hp.complete hq (t+(G.step+1:ℕ)) (-1) (fun j hj => by
        simp only [mul_neg_one]
        exact ih _ (by omega) _ rfl)
      simpa only [mul_neg_one, add_neg_cancel_right] using h'
    by_cases h' : t < (G.step+1:ℕ)
    · simpa [Int.toNat_of_nonneg (le_of_not_gt h)] using he t.toNat (by omega)
    have h'' := hp.complete hq (t-(G.step+1:ℕ)) 1 (fun j hj => by
      simp only [mul_one]
      exact ih _ (by omega) _ rfl)
    simpa only [mul_one, sub_add_cancel] using h''

theorem Polynomial.lift {p : ℤ → Vec d} (hp : G.Polynomial p) :
    ∃ q, G.Curve q ∧ ∀ n : ℤ, G.EquivMod (q n) (p n) := by
  obtain ⟨q,hq,he⟩ := hp.interpolate (G.step+1)
  exact ⟨q,hq,hp.unique hq he⟩

theorem Polynomial.lift_zmod {p : ℕ} {u : ZMod p → Vec d} (hu : G.Polynomial u) :
    ∃ g, G.Curve g ∧ ∀ n : ℤ, G.EquivMod (g n) (u (n : ZMod p)) :=
  hu.intCast.lift

#print axioms Polynomial.lift
#print axioms Polynomial.lift_zmod
end Cyclic.Orders.Nil.Model
end
