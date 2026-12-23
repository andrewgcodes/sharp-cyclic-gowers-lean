import OrdersNearFourDefs
import OrdersDescentLift
import OrdersControlNewton

/-! Four nearby displacements on a polynomial line determine a
displacement on the entire line. The smallness hypothesis forces the
low-weight Newton coefficients to vanish by lattice integrality. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Probe
open Finset Nil.Period
set_option autoImplicit false
variable {d m : ℕ} {G : Nil.Model d}

lemma coeff_bound {f : ℝ → ℝ} {ε : ℝ} (m : ℕ)
    (hf : ∀ n : ℕ, n ≤ m → |f n| ≤ ε) : |coeff f m| ≤ 2^m * ε := by
  induction m generalizing f ε with
  | zero => simpa [coeff] using hf 0 le_rfl
  | succ m ih =>
    rw [coeff]
    have hd (n : ℕ) (hn : n ≤ m) : |delta f n| ≤ ε + ε := by
      rw [delta, ← Nat.cast_succ]
      exact (abs_sub _ _).trans (add_le_add (hf _ (by omega)) (hf _ (by omega)))
    exact (ih hd).trans_eq (by ring)

lemma agree_low {x a b y : Vec d} (hy : G.level m y)
    (he : G.EquivMod (G.mul (G.mul a x) y) (G.mul b x))
    (hs : ∀ i, |b i - a i| < 1) : G.Agree m a b := by
  obtain ⟨z,hz,eq⟩ := Nil.Model.equiv_iff.mp he
  suffices ∀ j ≤ m, G.Agree j a b ∧ G.level j z from (this m le_rfl).1
  intro j hj
  induction j with
  | zero => exact ⟨fun _ h => by omega,fun _ h => by omega⟩
  | succ j ih =>
    obtain ⟨ha,hz'⟩ := ih (by omega)
    have h (i : Fin d) (hi : G.w i < j+1) : a i = b i ∧ z i = 0 := by
      have hm := congrFun eq i
      rw [G.mul_low (G.level_one _) hz' i (by omega),
          G.mul_low (G.level_one _) hy i (by omega),hy i (by omega), add_zero] at hm
      have hcross := G.cross_congr (G.law i)
        (x:=a) (x':=b) (y:=x) (y':=x) (fun l hl => ha l (by omega)) (fun _ _ => rfl)
      have ht : z i = b i - a i := by linarith only [hcross,hm]
      obtain ⟨n,hn⟩ := hz i
      have hb := hs i
      rw [← ht,hn,abs_lt] at hb
      have h₁ : (-1:ℤ) < n := by exact_mod_cast hb.1
      have h₂ : n < 1 := by exact_mod_cast hb.2
      have h0 : z i = 0 := by rw [hn,show n = 0 by omega,Int.cast_zero]
      exact ⟨(sub_eq_zero.mp (ht.symm.trans h0)).symm,h0⟩
    exact ⟨fun i h' => (h i h').1,fun i h' => (h i h').2⟩

def trunc (P : ℝ → Vec d) (m : ℕ) (t : ℝ) : Vec d :=
  fun i => ∑ j ∈ range m, coeff (fun u => P u i) j * bin j t

lemma trunc_succ (P : ℝ → Vec d) (m : ℕ) (t : ℝ) (i : Fin d) :
    trunc P (m+1) t i = trunc P m t i + coeff (fun u => P u i) m * bin m t :=
  sum_range_succ _ _

lemma trunc_full {P : ℝ → Vec d} (hp : ∀ i, uni.deg 3 (fun u => P u i)) (t : ℝ) :
    trunc P 4 t = P t := by
  funext i
  rw [trunc,← Fin.sum_univ_eq_sum_range]
  exact congrFun (newton (hp i)) t

lemma trunc_nat {P : ℝ → Vec d} (hp : ∀ i, uni.deg 3 (fun u => P u i)) {n : ℕ}
    (hn : n < m) (hm : m ≤ 4) : trunc P m n = P n := by
  rw [← trunc_full hp n]
  funext i
  apply sum_subset (range_mono hm)
  intro j _ hj
  rw [bin_nat,Nat.choose_eq_zero_of_lt (show n < j by simp only [mem_range] at hj; omega)]
  simp

lemma trunc_curve {P : ℝ → Vec d} {p q : ℤ → Vec d}
    (hp : G.Curve p) (hq : G.Polynomial q)
    (hP : ∀ i, uni.deg 3 (fun u => P u i))
    (hsmall : ∀ n : ℕ, n < 4 → ‖P n‖ ≤ 1/16)
    (he : ∀ n : ℕ, n < 4 → G.EquivMod (G.mul (P n) (p n)) (q n)) (hm : m ≤ 4) :
    G.Curve (fun n : ℤ => trunc P m n) := by
  induction m with
  | zero =>
    rw [show (fun n : ℤ => trunc P 0 n) = (fun _ => (0 : Vec d)) by funext n i; simp [trunc]]
    exact G.curve_const 0
  | succ m ih =>
    have hprev := ih (by omega)
    have hh (n : ℕ) (hn : n < m) :
        G.EquivMod (G.mul (trunc P m (n:ℤ)) (p n)) (q n) := by
      rw [Int.cast_natCast,trunc_nat hP hn (by omega)]
      exact he n (by omega)
    obtain ⟨y,hy,hrel⟩ := hq.next (k:=m) (hprev.mul hp) 0 1 (by simpa using hh)
    simp only [mul_one,zero_add,Int.cast_natCast] at hrel
    have hd (i : Fin d) : P m i - trunc P m m i = coeff (fun u => P u i) m := by
      have ht := trunc_succ P m m i
      rw [trunc_nat hP (Nat.lt_succ_self m) hm,bin_nat,Nat.choose_self,Nat.cast_one,mul_one] at ht
      exact sub_eq_iff_eq_add'.mpr ht
    have ha := agree_low hy (hrel.trans (he m (by omega)).symm) (fun i => by
      rw [hd]
      have hle : (2:ℝ)^m ≤ 2^3 := pow_le_pow_right₀ (by norm_num) (by omega)
      exact (coeff_bound (f:=fun u => P u i) (ε:=1/16) m (fun n hn =>
        (show |P n i| ≤ ‖P n‖ by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (P n) i).trans (hsmall n (by omega)))).trans_lt (by linarith))
    have hl : G.level m (fun i => coeff (fun u => P u i) m) := by
      intro i hi
      change coeff (fun u => P u i) m = 0
      rw [← hd i, ha i hi,sub_self]
    have hc := Nil.Model.correction_curve hl
    intro i
    simp only [trunc_succ]
    have h₁ : Nil.curveGrading.deg (G.w i) (fun n => trunc P m n i) := hprev i
    have h₂ : Nil.curveGrading.deg (G.w i)
        (fun n => bin m n * coeff (fun u => P u i) m) := hc i
    simp only [mul_comm (bin m _)] at h₂
    exact Nil.curveGrading.add h₁ h₂

theorem line {P : ℝ → Vec d} {p q : ℤ → Vec d} (hs : G.step ≤ 3)
    (hp : G.Polynomial p) (hq : G.Polynomial q)
    (hP : ∀ i, uni.deg 3 (fun u => P u i))
    (hsmall : ∀ n : ℕ, n < 4 → ‖P n‖ ≤ 1/16)
    (he : ∀ n : ℕ, n < 4 → G.EquivMod (G.mul (P n) (p n)) (q n)) (n : ℤ) :
    G.EquivMod (G.mul (P n) (p n)) (q n) := by
  obtain ⟨r,hr,hrp⟩ := hp.lift
  have h (j : ℕ) (hj : j < 4) := ((hrp j).mul_left (P j)).trans (he j hj)
  have hd := trunc_curve hr hq hP hsmall h (le_refl 4)
  simp only [trunc_full hP] at hd
  exact ((hrp n).symm.mul_left (P n)).trans
    (hq.unique (hd.mul hr) (fun j hj => by rw [Int.cast_natCast]; exact h j (by omega)) n)

#print axioms line
end Cyclic.Orders.NearFour.Probe
end
