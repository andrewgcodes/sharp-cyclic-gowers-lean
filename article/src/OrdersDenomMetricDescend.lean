import OrdersDenomMetricDefs
import OrdersMomentsDescent

/-! Propagate a common box on the maximal supports down the face lattice.
A descent uses two evaluations of the larger face and just one split test. -/
noncomputable section
namespace Cyclic.Orders.Agreement.MetricFaces
open Finset Coefficients Denom.Exact Moments Cube
open scoped Classical
set_option autoImplicit false

variable {k j d n D : ℕ} {H V : Type} [AddCommGroup H] [AddCommGroup V]
  {B : Balls V} {A : Word k → Params k H → V} {T : H → V} {P : Fin d → V}

def fits (B : Balls V) (D : ℕ) (A : Word k → Params k H → V)
    (T : H → V) (P : Fin d → V) (n : ℕ) (u : Word k) (c : Params k H) : Prop :=
  Thick B (n*D) (IBox n P) (A u c - face u T c)

lemma fits.mono {u : Word k} {c : Params k H} {l : ℕ}
    (h : fits B D A T P n u c) (hn : n ≤ l) : fits B D A T P l u c :=
  Thick.mono h (Nat.mul_le_mul_right D hn) fun _ hy => hy.mono hn

lemma lower_one {u : Word k} {i : Fin k} (hi : i ∉ u)
    {c : Params k H} {b : H} (hn : 1 ≤ n) (hs : TestEq B D A i c b (insert i u))
    (hg : fits B D A T P n (insert i u) (grow i c b))
    (hc : fits B D A T P n (insert i u) c) :
    fits B D A T P (3*n) u (tail i c b) := by
  rw [TestEq,if_pos (mem_insert_self _ _),erase_insert hi] at hs
  obtain ⟨x,hx,ex⟩ := hg
  obtain ⟨y,hy,ey⟩ := hc
  refine ⟨x-y,(hx.sub hy).mono (by omega),?_⟩
  have he := B.minus (B.minus ex ey) hs.2
  apply B.mono (show n*D+n*D+D ≤ 3*n*D by
    have := Nat.le_mul_of_pos_left D hn
    rw [Nat.mul_assoc]
    omega)
  rw [face_descend hi]
  convert he using 1
  abel

variable [Fintype H] {η : ℝ}

lemma lower_pr (h : MetricLaws B D A j η) {u : Word k} {i : Fin k}
    (hi : i ∉ u) (hu : (insert i u).card ≤ j) (hn : 1 ≤ n)
    {δ : ℝ} (he : pr (fun c => ¬fits B D A T P n (insert i u) c) ≤ δ) :
    pr (fun c => ¬fits B D A T P (3*n) u c) ≤ δ + δ + η := by
  let E := fun c => ¬fits B D A T P n (insert i u) c
  have hp := (union_bound _ _).trans
    (add_le_add ((pr_grow i E).le.trans he) ((pr_pad E H).le.trans he))
  rw [← pr_tail i]
  refine combine hp (h.split i) ?_
  rintro ⟨c,b⟩ hx hy
  obtain ⟨hg,hc⟩ := not_or.mp hx
  exact not_not.mpr (lower_one hi hn (not_not.mp hy _ hu) (not_not.mp hg) (not_not.mp hc))

/-- The exceptional proportion and the bit multiplier grow by at most three
for each new layer, regardless of the number of generators of the box. -/
lemma downward (h : MetricLaws B D A j η) (hη : 0 ≤ η) (hj : j ≤ k)
    (hn : 1 ≤ n) {E : ℕ} (hE : 1 ≤ E)
    (top : ∀ u : Word k, u.card = j →
      pr (fun c => ¬fits B D A T P (E*n) u c) ≤ (E:ℝ)*η)
    (q : ℕ) (u : Word k) (hu : u.card + q = j) :
    pr (fun c => ¬fits B D A T P (3^q*E*n) u c) ≤ ((3^q*E : ℕ):ℝ)*η := by
  induction q generalizing u with
  | zero => simpa only [pow_zero,one_mul] using top u hu
  | succ q ih =>
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < uᶜ.card by
      rw [card_compl,Fintype.card_fin]; omega)
    have hi' := mem_compl.mp hi
    have hv : (insert i u).card + q = j := by rw [card_insert_of_notMem hi']; omega
    have hp : 1 ≤ 3^q*E*n := Nat.mul_pos (Nat.mul_pos (by positivity) hE) hn
    have ht := lower_pr h hi' (by omega) hp (ih (insert i u) hv)
    rw [pow_succ',Nat.mul_assoc 3 (3^q) E,Nat.mul_assoc 3 (3^q*E) n]
    refine ht.trans ?_
    have hbase : (1:ℝ) ≤ ((3^q*E : ℕ):ℝ) := by
      exact_mod_cast (show 1 ≤ 3^q*E from Nat.mul_pos (by positivity) hE)
    rw [Nat.cast_mul (3:ℕ),Nat.cast_ofNat]
    linarith [mul_le_mul_of_nonneg_right hbase hη]

theorem compare_all (h : MetricLaws B D A j η) (hη : 0 ≤ η) (hj : j ≤ k)
    (hn : 1 ≤ n) {E : ℕ} (hE : 1 ≤ E)
    (top : ∀ u : Word k, u.card = j →
      pr (fun c => ¬fits B D A T P (E*n) u c) ≤ (E:ℝ)*η) :
    pr (fun c => ¬∀ u : Word k, u.card ≤ j → fits B D A T P (3^j*E*n) u c)
      ≤ ((2^k*(3^j*E) : ℕ):ℝ)*η := by
  let bad := fun u c => u.card ≤ j ∧ ¬fits B D A T P (3^j*E*n) u c
  have hb (u : Word k) : pr (bad u) ≤ ((3^j*E : ℕ):ℝ)*η := by
    by_cases hu : u.card ≤ j
    · have hle : 3^(j-u.card)*E ≤ 3^j*E :=
        Nat.mul_le_mul_right E (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
      have ht := downward h hη hj hn hE top (j-u.card) u (by omega)
      exact (pr_mono fun c hc hx => hc.2 (fits.mono hx (Nat.mul_le_mul_right n hle))).trans
        (ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) hη))
    · simpa [bad,hu,Gowers.pr_expect] using mul_nonneg (Nat.cast_nonneg (α := ℝ) (3^j*E)) hη
  have ha := pr_union_bound hb
  rw [size_word,volume] at ha
  rw [Nat.cast_mul (2^k),Nat.cast_pow,Nat.cast_ofNat,mul_assoc ((2:ℝ)^k)]
  refine (pr_mono ?_).trans ha
  intro c hc
  push Not at hc
  exact hc

#print axioms compare_all
end Cyclic.Orders.Agreement.MetricFaces
end
