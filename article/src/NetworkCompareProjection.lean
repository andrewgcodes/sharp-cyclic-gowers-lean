import NetworkCompareControl
import ShortTriple

noncomputable section
open Finset
open scoped Classical
namespace Cyclic.Network
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {n d k : ℕ}

open scoped Pointwise
open Cube (len values defects pr)
namespace Compare
variable {A : Finset V} {K : ℝ} {S : H → Prop} {E : H × H × H → Prop}
variable {B : H → H → V} {F : Finset (H → V)}

variable {W : Fin k → V} {T : H → Vec d}
variable [Module ℚ V] {P : H → Map d V}
variable {p q r s : H → V}

variable {M : ℕ} {D D' : Map d V} {U : Fin M → V}

lemma map_columns (D : Map d V) (x : X d) : D x = ∑ i, x i • D (Pi.single i 1) := by
  have h : (∑ i, x i • (Pi.single i (1:ℚ) : X d)) = x := by
    simp only [← Pi.single_smul',smul_eq_mul,mul_one]
    exact univ_sum_single x
  exact (congrArg D h.symm).trans (by simp only [map_sum,map_smul])

lemma push_column {A : Finset V} (hd : d ≤ n) (hA : BoundedColumns A D)
    {x : X d} (hx : Short.SmallVec (2^n) x) :
    D x ∈ Common.columns (insert 0 A) n := by
  rw [map_columns]
  obtain ⟨q,c,hq,hq',hc,he⟩ := Short.box_eval hx (fun i => D (Pi.single i 1))
  have hm : 2^n ≤ Common.minor n := Nat.pow_le_pow_right (by decide)
    (Nat.le_self_pow (by decide : 10 ≠ 0) _)
  have h₁ (i : Fin d) : D (Pi.single i 1) ∈ (insert 0 A : Finset V) - insert 0 A := by
    have ha : D (Pi.single i 1) ∈ (insert 0 A : Finset V) := mem_insert_of_mem (hA i)
    simpa only [sub_zero] using sub_mem_sub ha (mem_insert_self (0:V) A)
  have h₂ := Common.comb_mem hd c (fun i => (hc i).trans hm) _ h₁
  have h₃ := Common.col_mem (hq'.trans hm) h₂
  unfold ev at he
  rw [← he,← Nat.cast_smul_eq_nsmul ℚ,inv_smul_smul₀ (Nat.cast_ne_zero.mpr hq.ne')] at h₃
  exact h₃

lemma push_map (hd : d ≤ n) (hA : BoundedColumns A D) {Q : X d →ₗ[ℚ] X d}
    (hQ : ∀ i, Short.SmallVec (2^n) (Q (Pi.single i 1))) :
    BoundedColumns (Common.columns (insert 0 A) n) (D.comp Q) :=
  fun i => push_column hd hA (hQ i)

omit [Module ℚ V] in
lemma alphabet_card (hn : 2 ≤ n) (ha : A.card ≤ 2^n) :
    (insert 0 (A+A+A)).card ≤ 2^(testBits n) := by
  have h₁ : (A+A+A).card ≤ 2^(n*3) := by
    apply (card_add_le.trans (Nat.mul_le_mul (card_add_le.trans (Nat.mul_le_mul ha ha)) ha)).trans
    rw [← pow_add,← pow_add,show n+n+n = n*3 by ring]
  have h₂ : n*3+1 ≤ n^81 := by
    have hp : 4 ≤ n^2 := Nat.pow_le_pow_left hn 2
    have hm : 4*n ≤ n^3 := (Nat.mul_le_mul_right _ hp).trans_eq (by ring)
    exact (show n*3+1 ≤ n^3 by omega).trans (Nat.pow_le_pow_right (by omega) (by decide))
  apply (card_insert_le _ _).trans
  apply (Nat.add_le_add h₁ (one_le_pow₀ (show 1 ≤ (2:ℕ) by decide) (n := n*3))).trans
  rw [← mul_two,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (h₂.trans ((Nat.le_self_pow (by decide : 10 ≠ 0) _).trans
    (form_test n)))

def readoutAlphabet (n : ℕ) (A : Finset V) :=
  Common.columns (insert 0 (A+A+A)) (testBits n)

lemma alphabet_size (hn : 2 ≤ n) (ha : A.card ≤ 2^n) :
    (readoutAlphabet n A).card ≤ 2^(resultBits n) := by
  have ht := (hn.trans (le_form n)).trans (form_test n)
  apply (Common.columns_bound (alphabet_card hn ha) ht).trans
  apply Nat.pow_le_pow_right (by decide)
  exact ((Nat.pow_le_pow_right (show 0 < testBits n by omega)
    (by decide : 17 ≤ 60)).trans (Nat.le_self_pow (by decide : 9 ≠ 0) _)).trans (anchor_result n)

omit [AddCommGroup H] [Fintype H] in
lemma sum_columns (h : ∀ a, S a → BoundedColumns A (P a)) {t : Triple H} (ht : Three S t) :
    BoundedColumns (A+A+A) (sumMap P t) :=
  fun i => add_mem_add (add_mem_add (h _ ht.1 i) (h _ ht.2.1 i)) (h _ ht.2.2 i)

def Transfer (n : ℕ) (W : Fin k → V) (U : Fin M → V) (D D' : Map d V) :=
  ∀ z, Short.SmallVec (2^(anchorBits n)) z →
    Box (2^(anchorBits n)) W ((D-D') z) → Box (2^(resultBits n)) U (D z)

lemma postcomp_factors {Q : X d →ₗ[ℚ] X d} {C : Records.Forms (X d)}
    (D : Map d V) (hQ : ∀ z ∈ C.dualCoannihilator, Q z = 0) : Factors (D.comp Q) C := by
  intro z hz
  rw [LinearMap.comp_apply,hQ z hz,map_zero]

/-- Project only after the independent-anchor test has been fixed. All tested
columns fit the previously specified height. -/
theorem project (hn : 2 ≤ n) (hd : d ≤ n) (hA : BoundedColumns (A+A+A) D)
    {A₁ A₂ A₃ : Records.Forms (X d)}
    (h₁ : Short.ShortForms (2^(formBits n)) A₁)
    (h₂ : Short.ShortForms (2^(formBits n)) A₂)
    (h₃ : Short.ShortForms (2^(formBits n)) A₃)
    (hv : Verified n W (D-D') (A₁ ⊔ A₂ ⊔ A₃)) (ht : Transfer n W U D D') :
    Split (resultBits n) (readoutAlphabet n A) U D A₁ A₂ A₃ := by
  have hd' := hd.trans (le_form n)
  have hd'' := hd'.trans (form_test n)
  obtain ⟨Q₁,Q₂,Q₃,hq₁,hq₂,hq₃,hc,hs₁,hs₂,hs₃,hs⟩ :=
    Short.three_projection (hn.trans (le_form n)) hd' h₁ h₂ h₃
  let Q := (LinearMap.id : X d →ₗ[ℚ] X d) - Q₁ - Q₂ - Q₃
  refine ⟨D.comp Q₁,D.comp Q₂,D.comp Q₃,D.comp Q,?_,
    postcomp_factors _ hq₁,postcomp_factors _ hq₂,postcomp_factors _ hq₃,
    push_map hd'' hA hs₁,push_map hd'' hA hs₂,push_map hd'' hA hs₃,?_⟩
  · apply LinearMap.ext
    intro z
    simp only [Q,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply,
      LinearMap.id_apply,map_sub]
    abel
  · intro i
    exact ht (Q (Pi.single i 1)) ((hs i).bits_mono (test_anchor n)) (hv _ (hc _) (hs i))

#print axioms project
#print axioms alphabet_size

end Compare
end Cyclic.Network
end
