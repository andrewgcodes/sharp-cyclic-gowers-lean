import OrdersControlExactFourColumn
import OrdersCoordNearFourTent

/-! If there is no horizontal carry and the displacement is small, the
quadratic carries in the base column are integers of magnitude below
one. Only an unrestricted scalar integer can remain. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

namespace Primitive
open Gate.Compiler (Z)
open Row
open scoped Matrix
variable {r : ℕ} {Y : Type}

variable {u v : Vec r} {R δ : ℝ}

lemma pair_gap (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) (hδ : ‖v-u‖ ≤ δ) (i j : Fin r) :
    |v i*v j-u i*u j| ≤ 2*R*δ := by
  have hp := (norm_nonneg u).trans hu
  have he := (norm_nonneg (v-u)).trans hδ
  have h (k) : |v k-u k| ≤ δ := (Coord.abs_coord_le (v-u) k).trans hδ
  rw [show v i*v j-u i*u j = (v i-u i)*v j + u i*(v j-u j) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul (h i) ((Coord.abs_coord_le v j).trans hv) (abs_nonneg _) he)
    (mul_le_mul ((Coord.abs_coord_le u i).trans hu) (h j) (abs_nonneg _) hp)).trans_eq (by ring)

namespace Action
variable {S : Shape r Y} {f : Op r Y} (h : Action S f)

variable [Fintype Y] [DecidableEq Y]

variable {c : Col r Y}

lemma read_shift (hc : c base = 1) (hi : ∀ i, Z (c i)) (hd : 0 ≤ δ)
    (ha : ∀ i, |act S f v c i - h.mat u i base| ≤ δ) :
    ∃ z, ‖z‖ ≤ δ ∧ Nil.integral (v-u-z) ∧
      (v-u = z → ∀ i, c (x i) = 0) := by
  let z := fun i => c (x i) + v i - u i
  refine ⟨z,(pi_norm_le_iff_of_nonneg hd).mpr fun i => ?_,fun i => ?_,fun he i => ?_⟩
  · have hx := ha (x i)
    rw [act,lower,hc,mul_one,h.letter_entry] at hx
    exact (Real.norm_eq_abs _).le.trans hx
  · obtain ⟨m,hm⟩ := hi (x i)
    refine ⟨-m,?_⟩
    simp only [Pi.sub_apply,z,hm,Int.cast_neg]
    ring
  have hh := congrFun he i
  simp only [Pi.sub_apply,z] at hh
  linarith

lemma read_phase (hR : 16 ≤ R) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) (hδ : ‖v-u‖ ≤ δ)
    (hsmall : R^2 * δ ≤ 1)
    (hc : c base = 1) (hi : ∀ i, Z (c i))
    (ha : ∀ i, |act S f v c i - h.mat u i base| ≤ δ)
    (hx : ∀ i, c (x i) = 0) :
    ∃ z : ℤ, |h.mat v last base - h.mat u last base - z| ≤ δ := by
  have hq (i : Y) : c (slot2 i) = 0 := by
    have hh := ha (slot2 i)
    simp only [act,lower,hx,mul_zero,add_zero,hc,mul_one,h.pair_entry] at hh
    have hb := pair_gap hu hv hδ (S.l i) (S.rgt i)
    have ht : δ + 2*R*δ < 1 := by
      have h₁ : 2*(1+2*R) ≤ R^2 := by nlinarith
      have h₂ := mul_le_mul_of_nonneg_right h₁ ((norm_nonneg _).trans hδ)
      nlinarith only [hsmall,h₂]
    obtain ⟨n,hn⟩ := hi (slot2 i)
    have he : |(n:ℝ)| < 1 := by
      rw [← hn]
      exact lt_of_le_of_lt (by rw [abs_le] at hh hb ⊢;constructor <;> linarith) ht
    rw [abs_lt] at he
    have h₁ : (-1:ℤ) < n := by exact_mod_cast he.1
    have h₂ : n < 1 := by exact_mod_cast he.2
    rw [hn,show n = 0 by omega,Int.cast_zero]
  have hcol : c = Pi.single base 1 + c last • (Pi.single last 1 : Col r Y) := by
    funext j
    cases j <;> simp [hx,hq,hc]
  have hf : f v c = f v (Pi.single base 1) := by
    conv_lhs => rw [hcol,h.plus,h.scale]
    have e : f v (Pi.single last 1) = 0 := by
      convert h.last_zero v using 2
      ext j; simp [Pi.single_apply]
    rw [e,mul_zero,add_zero]
  obtain ⟨n,hn⟩ := hi last
  have hh := ha last
  rw [act,lower,hf,← h.last_entry,hn] at hh
  refine ⟨-n,?_⟩
  rw [Int.cast_neg]
  convert hh using 2
  ring

#print axioms read_phase
end Action
end Primitive
end Cyclic.Orders.NearFour.Exact
end
