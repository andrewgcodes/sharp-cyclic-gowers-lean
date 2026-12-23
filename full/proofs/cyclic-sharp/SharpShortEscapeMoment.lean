import SharpShortBalanceMean
import SharpShortEscapeSkew

/-! A finite family of multiples of one horizontal character detects
concentration on a short arc. Orthogonality gives an exact second moment. -/
noncomputable section
namespace Cyclic.Sharp.Balance.Escape
open MeasureTheory UnitAddTorus Finset Coord Vertical
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {d p : ℕ}
variable {N : ℕ}

def kernel (N : ℕ) (t : ℝ) : ℂ := ∑ j : Fin N, Gowers.e ((j.val:ℝ)*t)

lemma kernel_int (N : ℕ) (t : ℝ) (l : ℤ) : kernel N (t+l) = kernel N t := by
  apply sum_congr rfl
  intro j _
  rw [mul_add,show (j.val:ℝ)*l = ↑((j.val:ℤ)*l) by push_cast; rfl,Gowers.e_int]

lemma kernel_near (hN : 0 < N) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, (∃ l : ℤ, |t-l| ≤ δ) → (N:ℝ)/2 ≤ ‖kernel N t‖ := by
  have hc : Continuous (kernel N) := by
    unfold kernel Gowers.e
    fun_prop
  have hz : ‖kernel N 0‖ = (N:ℝ) := by simp [kernel]
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hc.norm.continuousAt
    ((N:ℝ)/2) (by positivity)
  refine ⟨δ/2,by positivity,?_⟩
  rintro t ⟨l,hl⟩
  have ht := hd (x := t-l) (by rw [Real.dist_eq,sub_zero]; linarith)
  rw [Real.dist_eq,hz,abs_lt] at ht
  have he := kernel_int N (t-l) l
  rw [sub_add_cancel] at he
  rw [he]
  linarith

lemma nsmul_pairing (j : ℕ) (k : Z d) (x : Vec d) :
    pairing (j • k) x = (j:ℝ) * pairing k x := by
  induction j with
  | zero => simp [pairing]
  | succ j ih =>
    rw [succ_nsmul,pairing_add,ih,Nat.cast_succ,add_mul,one_mul]

lemma multiple_inj {k : Z d} (hk : k ≠ 0) :
    Function.Injective (fun j : Fin N => j.val • k) := by
  obtain ⟨l,hl⟩ : ∃ l, k l ≠ 0 := Function.ne_iff.mp hk
  intro i j he
  have h := congrFun he l
  simp only [Pi.smul_apply,nsmul_eq_mul] at h
  exact Fin.ext (by exact_mod_cast mul_right_cancel₀ hl h)

lemma kernel_char (N : ℕ) (k : Z d) (x : Vec d) :
    kernel N (pairing k x) = ∑ j : Fin N, mFourier (j.val • k) (Ext.torus x) := by
  simp only [kernel,mFourier_torus,nsmul_pairing]

lemma second_moment {X : Type} [Fintype X] [Nonempty X] (F : Fin N → X → ℂ)
    (h : ∀ i j, (𝔼 x, F i x * conj (F j x)) = if i = j then 1 else 0) :
    (𝔼 x, ‖∑ i, F i x‖^2) = (N:ℝ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_expect]
  simp only [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,sum_mul,mul_sum]
  rw [expect_sum_comm]
  simp only [expect_sum_comm,h]
  simp

lemma torus_frac (a : Vec d) (t : ℝ) : Ext.torus (frac a t) = Ext.torus (t • a) := by
  rw [← split a t,Ext.torus_add,show Ext.torus (whole a t) = 0 from Ext.torus_int _,add_zero]

variable [NeZero p]

lemma offset_mean {a : Vec d} (ha : Coord.integral ((p:ℝ) • a))
    {k : Z d} (hne : ¬∃ z : ℤ, pairing k a = z) (b : Vec d) :
    (𝔼 h : ZMod p, mFourier k (Ext.torus (frac a h.val - b))) = 0 := by
  simp only [sub_eq_add_neg,Ext.torus_add,torus_frac,torus_char_add]
  rw [← expect_mul]
  exact (congrArg (· * mFourier k (Ext.torus (-b))) (orbit_mean ha k hne)).trans (zero_mul _)

theorem kernel_mean {a : Vec d} (ha : Coord.integral ((p:ℝ) • a)) (k : Z d) (b : Vec d)
    (h : ∀ i j : Fin N, i ≠ j → ¬∃ z : ℤ, pairing (i.val • k - j.val • k) a = z) :
    (𝔼 x : ZMod p, ‖kernel N (pairing k (frac a x.val - b))‖^2) = (N:ℝ) := by
  simp_rw [kernel_char]
  apply second_moment (fun i : Fin N => fun x : ZMod p =>
    mFourier (i.val • k) (Ext.torus (frac a x.val - b)))
  intro i j
  simp only [← mFourier_neg,← mFourier_add,← sub_eq_add_neg]
  by_cases hij : i = j
  · simp [hij,mFourier_zero,expect_const]
  · rw [if_neg hij]
    exact offset_mean ha (h i j hij) b

theorem concentration_le {a : Vec d} (ha : Coord.integral ((p:ℝ) • a)) (k : Z d) (b : Vec d)
    (h : ∀ i j : Fin N, i ≠ j → ¬∃ z : ℤ, pairing (i.val • k - j.val • k) a = z)
    {ε : ℝ} (hN : 0 < N) (he : 4 ≤ ε * (N:ℝ))
    (P : ZMod p → Prop)
    (hp : ∀ x, P x → (N:ℝ)/2 ≤ ‖kernel N (pairing k (frac a x.val-b))‖) :
    Cube.pr P ≤ ε := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((N:ℝ)/2)^2)
  rw [Gowers.pr_expect,expect_mul]
  refine le_trans ?_ ((kernel_mean ha k b h).le.trans ?_)
  · apply expect_le_expect
    intro x _
    split
    next hx => rw [one_mul]; exact pow_le_pow_left₀ (by positivity) (hp x hx) _
    next => rw [zero_mul]; exact sq_nonneg _
  · nlinarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg N : (0:ℝ) ≤ N)]

#print axioms kernel_mean
#print axioms concentration_le
end Cyclic.Sharp.Balance.Escape
end
