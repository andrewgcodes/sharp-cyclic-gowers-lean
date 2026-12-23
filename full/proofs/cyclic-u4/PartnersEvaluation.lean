import PartnersMatrices

/-! Return from columns to the original rows. All omitted terms together
factor through the sum of the first observation and the common one. -/
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Partners
open Counting Cube Network.Compare
set_option autoImplicit false
set_option exponentiation.threshold 1024
open Short Records
open Network (Vec Small)
variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
  {n m b k d r : ℕ} {K R : ℝ} {B : H → H → V} {S : H → Prop}
  {W : Fin k → V} {T : H → Vec d} {P : H → Map d V} {U : H → Fin r → V}
  {A₁ A₂ A₃ : H → Forms (X d)} {Z Z' : Forms (X d)} {L : Finset V}
  {J₁ J₂ J₃ : Triple H → Map d V} {E : Triple H → Prop}

open Denom.Exact (RBox flatten metricLoss)
variable {a j : ℕ} {π : Map d (X d)} {A : Finset V} {p q u : H → H → Map d V}

def stack (Q : Fin j → Fin d → V) : Fin (d*j) → V :=
  flatten (fun i l => Q l i : Fin d → Fin j → V)

omit [Module ℚ V] in
theorem read_column {Q : Fin j → Fin d → V} {f : Fin d → V}
    (h : RBox b Q f) (i : Fin d) : RBox b (stack Q) (f i) := by
  obtain ⟨D,z,hp,hD,hz,he⟩ := h
  refine RBox.flatten (P := (fun i l => Q l i : Fin d → Fin j → V)) i
    ⟨D,z,hp,hD,hz,?_⟩
  simpa only [Denom.Exact.ev,Finset.sum_apply,Pi.smul_apply] using congrFun he i

theorem evaluate {Q : Fin j → Fin d → V} {D : Map d V}
    (hm : 2 ≤ m) (hd : d ≤ m) (h : RBox b Q (columns π D))
    {z : X d} (hs : SmallVec (2^m) z) :
    RBox ((m+b)^5) (stack Q) ((D.comp π) z) := by
  rw [expand]
  exact box_combo_bits (hm.trans (Nat.le_add_right _ _)) (hd.trans (Nat.le_add_right _ _))
    (hs.bits_mono (Nat.le_add_right _ _)) (f := columns π D)
    (fun i => box_bits_mono (read_column h i) (Nat.le_add_left _ _))

omit [AddCommGroup H] in
theorem observed_range (T : H → Vec d) {M : Map d V} (h : Factors M Z) :
    len (values (fun x => M (Short.rat (T x)))) ≤ rangeSize (cloud T) Z := by
  let f := fun x : cloud T => M x.val
  have he : levels f ≤ levels (evaluation (cloud T) Z) := by
    apply levels_le
    intro x y hxy
    have hd : x.val - y.val ∈ Z.dualCoannihilator := by
      rw [Submodule.mem_dualCoannihilator]
      intro g hg
      rw [map_sub,sub_eq_zero]
      exact (form_equality _ _).mp hxy g hg
    exact sub_eq_zero.mp ((map_sub _ _ _).symm.trans (h _ hd))
  apply Nat.cast_le.mpr
  apply le_trans _ he
  apply card_le_card
  apply image_subset_iff.mpr
  intro x _
  exact mem_image.mpr ⟨⟨Short.rat (T x),value_mem (Short.rat ∘ T) x⟩,mem_univ _,rfl⟩

lemma omitted {M J : Map d V} {C : Forms (X d)}
    (hπ : ∀ z ∈ Z.dualCoannihilator, π z = z) (hj : Factors J C) :
    Factors (M - (M-J).comp π) (C ⊔ Z) := by
  intro z hz
  rw [Submodule.dualCoannihilator_sup_eq,Submodule.mem_inf] at hz
  rw [LinearMap.sub_apply,LinearMap.comp_apply,hπ z hz.2,LinearMap.sub_apply,hj z hz.1]
  simp

omit [Module ℚ V] in
lemma append_right (Q : Fin j → V) {v : V} (hv : RBox b W v) :
    RBox b (Fin.append Q W) v := by
  obtain ⟨D,z,hp,hD,hz,he⟩ := hv
  refine ⟨D,Fin.append 0 z,hp,hD,Denom.Exact.append_bound (by simp) hz,?_⟩
  rw [Denom.Exact.ev_append,he]
  simp [Denom.Exact.ev]

def rowBits (m b : ℕ) := (m+b)^5 + m + 1

omit [AddCommGroup H] in
lemma restore (g : Given n K B S T P W) (hn : n ≤ m)
    (hπ : ∀ z ∈ Z.dualCoannihilator, π z = z) (hz : Inexpensive (2^m) R (cloud T) Z)
    {Q : Fin j → Fin d → V} {x : H} (hx : S x)
    (hc : Inexpensive (2^m) R (cloud T) (A₁ x))
    {J : Map d V} (hj : Factors J (A₁ x)) (hq : RBox b Q (columns π (P x - J))) :
    ∃ C : Finset V, len C ≤ K * (R*R) ∧
      ∀ y, ∃ v ∈ C, RBox (rowBits m b) (Fin.append (stack Q) W) (B x y - v) := by
  let D := P x - (P x - J).comp π
  let f := fun y => D (Short.rat (T y))
  obtain ⟨t,ht,he⟩ := g.obs x hx
  have hf : len (values f) ≤ R*R :=
    (observed_range T (M := D) (omitted hπ hj)).trans (hc.sup hz).2
  refine ⟨values t + values f,H6.sum_bound ht hf,?_⟩
  intro y
  refine ⟨t y + f y,add_mem_add (value_mem t y) (value_mem f y),?_⟩
  have hvec := (smallVec_rat (by positivity) (g.hT y)).bits_mono hn
  have h₁ := evaluate (g.hn.trans hn) (g.hd.trans hn) hq hvec
  have h₂ : RBox m W (B x y - P x (Short.rat (T y)) - t y) := box_bits_mono (he y) hn
  have h := (h₁.left W).add (append_right (stack Q) h₂)
  unfold rowBits
  convert h using 1
  simp only [f,D,LinearMap.sub_apply]
  abel

#print axioms evaluate
#print axioms observed_range
#print axioms restore


def Cover (B : H → H → V) (K : ℝ) (density tags rank bits : ℕ) :=
  ∃ j ≤ rank, ∃ (W : Fin j → V) (Y : H → Prop) (C : H → Finset V),
    size H/K^density ≤ num Y ∧ (∀ x, len (C x) ≤ K^tags) ∧
    ∀ x, Y x → ∀ y, ∃ v ∈ C x, RBox bits W (B x y - v)

def coverRank (a m : ℕ) := m * matrixRank a m + m
def coverBits (a b m : ℕ) := rowBits m (matrixBits a b m)

theorem finish (g : Given n K B S T P W) (hkn : K ≤ 2^n)
    (h : State n K m b (K^a) L T U P A₁ A₂ A₃ Z (unary₁ p) (unary₂ q) (unary₃ u) E)
    (ha : 1 ≤ a) (hr : r ≤ m) (hw : k ≤ m) (hA : A.card ≤ 2^m) (hl : L.card ≤ 2^m)
    (hp : ∀ i, S i → BoundedColumns A (P i)) (hes : ∀ t, E t → S t.1) :
    Cover B K (metricLoss a) (1+(a+a)) (coverRank a m) (coverBits a b m) := by
  have hnm := (Nat.le_self_pow (by decide : 270 ≠ 0) n).trans h.height
  have h2 := g.hn.trans hnm
  have hd := g.hd.trans hnm
  obtain ⟨s,π,Y,j,Q,hπ,hY,hj,hq⟩ := one_slice h2 hd hr g.hk
    (hkn.trans (pow_le_pow_right₀ (by norm_num) hnm)) ha hA hl hp h.mass hes h.common.1 h.good
  have hC (x : H) (hx : Y x) := restore g hnm hπ h.common (hq x hx).1 (h.c₁ x)
    (hq x hx).2.1 (hq x hx).2.2
  choose! C hC' hc using hC
  refine ⟨d*j+k,Nat.add_le_add (Nat.mul_le_mul hd hj) hw,Fin.append (stack Q) W,Y,
    fun x => if Y x then C x else ∅,hY,?_,?_⟩
  · intro x
    by_cases hx : Y x
    · simp only [if_pos hx,pow_add,pow_one]
      exact hC' x hx
    · simp only [if_neg hx]
      have hk := g.hk
      simp only [len,card_empty,Nat.cast_zero]
      exact pow_nonneg ((by linarith : 0 ≤ K)) _
  · intro x hx
    simp only [if_pos hx]
    exact hc x hx

#print axioms finish

end Cyclic.Partners
end
