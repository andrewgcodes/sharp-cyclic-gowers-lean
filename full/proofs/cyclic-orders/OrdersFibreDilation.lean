import OrdersFibreProjection

/-! Dilation with an approximate rational box. Projecting the within-tag
differences makes the dilated projection constant on each colour.
Only the projected character needs the interval obstruction. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Coefficients Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
namespace Coarse
open Network Network.Dilation
variable {H V : Type} [AddCommGroup H] [AddCommGroup V] [Module ℚ V]
  {B : Balls V} {D : Finset V} {k d n m t p e b j : ℕ}

abbrev read (A : Fin d → V) : Read d V := Fintype.linearCombination ℚ A

def width (m b l : ℕ) := 2^(l+l+1) * rowWidth m b
def det (d m b l : ℕ) := Short.height d (width m b l)
def carry (d m b l : ℕ) := d * (Short.bound d (width m b l) * b)
def coeff (d m b l : ℕ) := d * (d * (det d m b l * 2^(l+l+1)) * b)

variable [Fintype H] {l a c : ℕ}

theorem metric_cells (hB : Short.Lift.Stable B)
    (z : H → Q d) (A : Read d V) (χ : H →+ Tor d) (P : Fin k → V)
    (u v : H → V) (hz : ∀ x, Bound b (z x)) (hr : ∀ x, res d (z x) = χ x)
    (hu : cnt u ≤ a) (hv : cnt v ≤ c)
    (he : ∀ x, Thick B t (RBox l P) (A (dil m z x) + dil m u x - v x)) :
    ∃ (N : ℕ) (R : IMat d d) (M : IMat k d), 0 < N ∧ N ≤ det d m b l ∧
      (∀ x, Bound (carry d m b l) (mapQ R (z x))) ∧
      (∀ x, Bound (coeff d m b l) (mapQ M (z x))) ∧
      cnt (fun x => mapQ R (dil m z x)) ≤ rowCells a c ∧
      ∀ x, B.near (d*(t+t)) (N • A (z x) -
        (A (mapQ R (z x)) + read P (mapQ M (z x)))) := by
  let tag := fun x => (dil m u x, v x)
  have hu' : cnt (dil m u) ≤ a*a :=
    cnt_sub (cnt_map (fun y => m • y) hu) (precompose u (fun y => m • y) hu)
  have htag : cnt tag ≤ rowCells a c := (pair_values _ _).trans (Nat.mul_le_mul hu' hv)
  let I := {q : H×H // tag q.1 = tag q.2}
  have hw (i : I) : ∃ w : Vec d, dil m z i.val.1 - dil m z i.val.2 = rat w :=
    integral_vec (by rw [Integral,map_sub,(dil_integral hr m i.val.1 : res d _ = 0),
      (dil_integral hr m i.val.2 : res d _ = 0),sub_self])
  choose w hw' using hw
  have hw'' (i : I) : Small (rowWidth m b) (w i) := by
    rw [← bound_rat_iff,← hw',rowWidth,Nat.cast_add]
    exact (dil_bound hz m _).sub (dil_bound hz m _)
  have h (i : I) : Thick B (t+t) (RBox (l+l+1) P) (A (rat (w i))) := by
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj i.property
    have hh := thick_diff (he i.val.1) (he i.val.2)
    rw [h₁,h₂,sub_sub_sub_cancel_right,add_sub_add_right_eq_sub] at hh
    rwa [← hw', map_sub]
  obtain ⟨N,R,M,hN,hN',hR,hM,hw₀,hrow⟩ := metric_split hB A P hw'' h
  refine ⟨N,R,M,hN,hN',?_,?_,?_,fun x => hrow (z x)⟩
  · intro x
    unfold carry
    rw [Nat.cast_mul,Nat.cast_mul]
    exact mapQ_bound hR (hz _)
  · intro x
    unfold coeff
    rw [Nat.cast_mul,Nat.cast_mul]
    exact mapQ_bound hM (hz _)
  · apply le_trans _ htag
    apply cnt_of_equal
    intro x y hxy
    rw [← sub_eq_zero,← map_sub,hw' (⟨(x,y),hxy⟩ : I)]
    exact hw₀ _

lemma use_int {A : Fin d → V} (hA : ∀ i, Uses n D (A i)) {z : Q d}
    (hi : Integral z) (hb : Bound (↑(2^j : ℕ)) z) :
    Uses (d*(n+j+1)) D (read A z) := by
  obtain ⟨v,rfl⟩ := integral_vec hi
  rw [read,eval_int]
  have hh := Uses.sum univ (f := fun i => v i • A i)
    (fun i _ => (hA i).zsmul (bound_rat_iff.mp hb i))
  rw [card_univ,Fintype.card_fin] at hh
  exact hh

def partBits (d k n j : ℕ) := d*(n+j+1) + k*(n+j+1) + 1 + j

theorem row_part (hp : Nat.Prime p) (hann : ∀ x : H, p^e • x = 0)
    (hB : Short.Lift.Stable B)
    (hm : 2*rowCells a c ≤ m) (hpos : 0 < rowCells a c)
    (hl : det d m b l + carry d m b l + coeff d m b l ≤ 2^j)
    (hdet : 2^j < p) (hlarge : (rowCells a c)^iterations (carry d m b l) < p)
    (z : H → Q d) (A : Fin d → V) (χ : H →+ Tor d) (P : Fin k → V)
    (hA : ∀ i, Uses n D (A i)) (hP : ∀ i, Uses n D (P i))
    (u v : H → V) (hz : ∀ x, Bound b (z x)) (hr : ∀ x, res d (z x) = χ x)
    (hu : cnt u ≤ a) (hv : cnt v ≤ c)
    (he : ∀ x, Thick B t (RBox l P) (read A (dil m z x) + dil m u x - v x)) :
    ∃ (β : H →+ Tor k) (U : H → V), (∀ x, Uses (partBits d k n j) D (U x)) ∧
      ∀ x, B.near (d*(t+t)) (read A (z x) - (U x + read P (rep (β x)))) := by
  obtain ⟨N,R,M,hN,hN',hR,hM,htg,hrow⟩ :=
    metric_cells hB z (read A) χ P u v hz hr hu hv he
  have h₁ (Z : IMat k d) (x : H) : res k (mapQ Z (z x)) = (mapT Z).comp χ x := by
    rw [res_mapQ,hr,AddMonoidHom.comp_apply]
  have h₂ (x : H) : res d (mapQ R (z x)) = (mapT R).comp χ x := by
    rw [res_mapQ,hr,AddMonoidHom.comp_apply]
  have hs : (mapT R).comp χ = 0 := by
    apply dilation_obstruction hp hann hpos hm hlarge (fun x => mapQ R (z x))
      (fun y => m • y) h₂ hR
    simpa only [dil,map_sub,map_nsmul] using htg
  have hn : N ≤ 2^j := by omega
  obtain ⟨β,hβ⟩ := divide_char hp hann hN (hn.trans_lt hdet) ((mapT M).comp χ)
  let W := fun x => mapQ M (z x) - N • rep (β x)
  let U := fun x => (N:ℚ)⁻¹ • (read A (mapQ R (z x)) + read P (W x))
  refine ⟨β,U,fun x => ?_,fun x => ?_⟩
  · have h₃ := use_int (j := j) hA ((h₂ x).trans (DFunLike.congr_fun hs x))
      ((hR x).mono (Nat.cast_le.mpr (by omega)))
    have h₄ : Integral (W x) := by
      rw [Integral,show W x = _ from rfl,map_sub,map_nsmul,res_rep,h₁,hβ,sub_self]
    have h₅ := (hM x).sub ((rep_bound (β x)).scale N)
    rw [mul_one,← Nat.cast_add] at h₅
    have h₆ := use_int (j := j) hP h₄ (h₅.mono (Nat.cast_le.mpr (by omega)))
    exact (h₃.add h₆).div hN hn
  · have hx := hB ((N:ℚ)⁻¹) (hrow x)
    have hp' : (N:ℚ) ≠ 0 := by positivity
    rw [smul_sub,← Nat.cast_smul_eq_nsmul ℚ,inv_smul_smul₀ hp'] at hx
    unfold U W
    rw [map_sub,map_nsmul,← add_sub_assoc,smul_sub,← Nat.cast_smul_eq_nsmul ℚ,
      inv_smul_smul₀ hp',sub_add_cancel]
    exact hx

#print axioms metric_cells
#print axioms row_part
end Coarse
end Cyclic.Orders.Agreement
end
