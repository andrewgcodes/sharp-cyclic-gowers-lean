import CoordCube
import Mathlib.Tactic.FieldSimp

/-!
# Lifting quotient polynomials along the integers
The only interpolation is triangular. Agreement up to time k forces the
defect at k to have integral coordinates of weights below k. Removing them
gives a correction in level k. After time three there is no freedom left.
-/
noncomputable section
namespace Cyclic.Coord
open Finset
set_option autoImplicit false
variable {a d k : ℕ}

namespace BoolPoly

private def toggle (j : Fin a) (t : Vertex a) : Vertex a :=
  if j ∈ t then t.erase j else insert j t

private lemma toggle_ne (j : Fin a) (t : Vertex a) : toggle j t ≠ t := by
  intro he
  have h : j ∈ toggle j t ↔ j ∈ t := by rw [he]
  by_cases hj : j ∈ t <;> simp [toggle,hj] at h

private lemma toggle_twice (j : Fin a) (t : Vertex a) : toggle j (toggle j t) = t := by
  by_cases hj : j ∈ t <;> simp [toggle,hj]

private lemma sign_insert (j : Fin a) (s t : Vertex a) (hj : j ∉ s) (ht : j ∉ t) (r : ℝ) :
    (-1 : ℝ)^(a+t.card) * (r * mono s t) +
      (-1)^(a+(insert j t).card) * (r * mono s (insert j t)) = 0 := by
  have h : s ⊆ insert j t ↔ s ⊆ t := by
    refine ⟨fun hs i hi => (mem_insert.mp (hs hi)).resolve_left ?_, fun hs => hs.trans (subset_insert _ _)⟩
    exact fun e => hj (e ▸ hi)
  by_cases H : s ⊆ t <;> simp [mono,h,H,card_insert_of_notMem ht, ← Nat.add_assoc, pow_succ]

lemma alternating {f : Vertex a → ℝ} (hf : BoolPoly k f) (hk : k < a) :
    ∑ t : Vertex a, (-1 : ℝ)^(a+t.card) * f t = 0 := by
  induction hf with
  | term s hs r =>
    obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card
      (show s.card < (univ : Vertex a).card by simpa using hs.trans_lt hk)
    refine sum_involution (fun t _ => toggle j t) ?_
      (fun t _ _ => toggle_ne j t) (fun _ _ => mem_univ _) (fun t _ => toggle_twice j t)
    intro t _
    by_cases ht : j ∈ t
    · rw [add_comm]
      simpa [toggle, ht] using sign_insert j s (t.erase j) hj (notMem_erase _ _) r
    simpa [toggle,ht] using sign_insert j s t hj ht r
  | add _ _ ih ig => simp only [mul_add, sum_add_distrib, ih, ig, add_zero]

lemma integral_last {f : Vertex a → ℝ} (hf : BoolPoly k f) (hk : k < a)
    (hi : ∀ t, t ≠ univ → ∃ n : ℤ, f t = n) : ∃ n : ℤ, f univ = n := by
  let s := (univ : Finset (Vertex a)).erase univ
  have h : ∀ t ∈ s, ∃ n : ℤ, f t = n := fun t ht => hi t (mem_erase.mp ht).1
  choose! z hz using h
  refine ⟨-∑ t ∈ s, (-1 : ℤ)^(a+t.card) * z t, ?_⟩
  rw [Int.cast_neg, Int.cast_sum, eq_neg_iff_add_eq_zero]
  have he : ∑ t ∈ s, (((-1 : ℤ)^(a+t.card) * z t : ℤ) : ℝ) =
      ∑ t ∈ s, (-1 : ℝ)^(a+t.card) * f t := by
    exact sum_congr rfl (fun t ht => by simp [hz t ht])
  rw [he]
  have ha := hf.alternating hk
  rw [← add_sum_erase _ _ (mem_univ (univ : Vertex a))] at ha
  have hs : (-1 : ℝ)^(a+a) = 1 := by rw [← two_mul, pow_mul]; simp
  simpa only [s,card_univ,Fintype.card_fin,hs,one_mul] using ha

end BoolPoly

/-- The interpolation factor is one at k and zero at the earlier natural numbers. -/
def bump (k : ℕ) (n : ℤ) : ℝ := ∏ j ∈ range k, ((k : ℝ) - j)⁻¹ * ((n : ℝ) - j)

lemma bump_self (k : ℕ) : bump k k = 1 := by
  apply prod_eq_one
  intro j hj
  have h : (j : ℝ) < k := by exact_mod_cast mem_range.mp hj
  simp [inv_mul_cancel₀ (sub_ne_zero.mpr h.ne')]

lemma bump_before {j k : ℕ} (h : j < k) : bump k j = 0 := by
  exact prod_eq_zero (mem_range.mpr h) (by simp)

lemma bump_poly (k : ℕ) : curveGrading.deg k (bump k) := by
  have hX : curveGrading.deg 1 (fun n : ℤ => (n : ℝ)) :=
    ⟨Polynomial.X, by simp, by simp⟩
  have step (j : ℕ) : curveGrading.deg 1
      (fun n : ℤ => ((k : ℝ) - j)⁻¹ * ((n : ℝ) - j)) :=
    curveGrading.scale _ (curveGrading.sub hX (curveGrading.const _))
  suffices ∀ m : ℕ, curveGrading.deg m
      (fun n : ℤ => ∏ j ∈ range m, ((k : ℝ) - j)⁻¹ * ((n : ℝ) - j)) from this k
  intro m
  induction m with
  | zero => simpa using curveGrading.const (k := 0) 1
  | succ m ih => simp only [prod_range_succ]; exact curveGrading.mul ih (step m)

namespace Model
variable {G : Model d}

lemma correction_curve {x : Vec d} (hx : G.level k x) :
    G.Curve (fun n => bump k n • x) := by
  intro i
  change curveGrading.deg (G.w i) (fun n => bump k n * x i)
  by_cases h : G.w i < k
  · simp [hx i h]
    exact curveGrading.const 0
  have h' := curveGrading.mono (le_of_not_gt h) (bump_poly k)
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
      simpa [bump_self] using he'
    simpa [bump_before e] using he j e

lemma Polynomial.complete {p q : ℤ → Vec d} (hp : G.Polynomial p) (hq : G.Curve q)
    (x h : ℤ) (he : ∀ j : ℕ, j < 4 → G.EquivMod (q (x + j*h)) (p (x + j*h))) :
    G.EquivMod (q (x + 4*h)) (p (x + 4*h)) := by
  obtain ⟨y,hy,he'⟩ := hp.next hq x h he
  simpa [G.level_four hy] using he'

/-- Four consecutive values determine a cubic polynomial on the quotient. -/
lemma Polynomial.unique {p q : ℤ → Vec d} (hp : G.Polynomial p) (hq : G.Curve q)
    (he : ∀ j : ℕ, j < 4 → G.EquivMod (q j) (p j)) (n : ℤ) :
    G.EquivMod (q n) (p n) := by
  suffices ∀ m : ℕ, ∀ t : ℤ, (2*t-3).natAbs = m → G.EquivMod (q t) (p t) from
    this _ n rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro t ht
    by_cases h : t < 0
    · have h' := hp.complete hq (t+4) (-1) (fun j hj => ih _ (by omega) _ rfl)
      simpa using h'
    by_cases h' : t < 4
    · simpa [Int.toNat_of_nonneg (le_of_not_gt h)] using he t.toNat (by omega)
    have h'' := hp.complete hq (t-4) 1 (fun j hj => ih _ (by omega) _ rfl)
    simpa using h''

theorem Polynomial.lift {p : ℤ → Vec d} (hp : G.Polynomial p) :
    ∃ q, G.Curve q ∧ ∀ n : ℤ, G.EquivMod (q n) (p n) := by
  obtain ⟨q,hq,he⟩ := hp.interpolate 4
  exact ⟨q,hq,hp.unique hq he⟩

theorem Polynomial.lift_zmod {N : ℕ} {p : ZMod N → Vec d} (hp : G.Polynomial p) :
    ∃ q, G.Curve q ∧ ∀ n : ℤ, G.EquivMod (q n) (p (n : ZMod N)) :=
  hp.intCast.lift

end Model
#print axioms BoolPoly.alternating
#print axioms Model.Polynomial.lift
#print axioms Model.Polynomial.lift_zmod
end Cyclic.Coord
