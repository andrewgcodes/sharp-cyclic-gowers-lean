import DenomScalarTurn
import ShortRows

/-! Transfer one short integral model of the rounded observation to a
rational model for the original labels using a common pivot minor. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Cyclic.Denom.Scalar
open Counting Cube Exact
set_option autoImplicit false

variable {V : Type} [AddCommGroup V]
variable {ι : Type} [Fintype ι]
variable {a b d k l n r : ℕ}


variable {H : Type} {m Q e : ℕ}

/-- A single nonzero minor interpolates the observation from actual
anchor points in the model. -/
theorem anchors {A : Finset H} {f : H → ℤ} {P : Fin d → ℚ}
    (hr : 2 ≤ r) (hd : d ≤ r) (h : ∀ x ∈ A, IBox r P (f x : ℚ)) :
    ∃ e ≤ r, ∃ (X : Fin e → H) (D : ℕ), (∀ i, X i ∈ A) ∧ 0 < D ∧ D ≤ 2^(r^5) ∧
      ∀ x ∈ A, ∃ c : Fin e → ℤ, (∀ i, (c i).natAbs ≤ 2^(r^5)) ∧
        D • f x = ∑ i, c i * f (X i) := by
  have h₁ (x : A) : ∃ z : Fin d → ℤ, (∀ i, (z i).natAbs ≤ 2^r) ∧
      (f x : ℚ) = ∑ j, z j • P j := h x x.property
  choose z hz he using h₁
  obtain ⟨p⟩ := Short.exists_pivot z hz
  have hb := Short.bound_le hr hd (le_refl (2^r))
  refine ⟨p.k,p.le.trans hd,fun i => (p.row i).val,p.D,fun i => (p.row i).property,
    p.D_pos, p.D_le.trans (Short.height_le_bound.trans hb),?_⟩
  intro x hx
  let u : A := ⟨x,hx⟩
  refine ⟨p.coeff (z u),fun i => (p.coeff_le _ (hz u) i).trans hb,?_⟩
  have hrec := p.reconstruct_list P (z u)
    (Submodule.subset_span (Set.mem_range_self u))
  simp only [← he] at hrec
  apply Int.cast_injective (α := ℚ)
  simp only [nsmul_eq_mul,Int.cast_sum,Int.cast_mul,Int.cast_natCast]
  simp only [zsmul_eq_mul,nsmul_eq_mul] at hrec
  exact hrec

theorem relation_mem {S : Finset V} {v : V} {W : Fin e → V} {D : ℕ} {c : Fin e → ℤ}
    (he : e+1 ≤ r) (hv : v ∈ S) (hw : ∀ i, W i ∈ S)
    (hd : D ≤ 2^b) (hc : ∀ i, (c i).natAbs ≤ 2^b) :
    D • v - ev W c ∈ tests S b r := by
  have hu : IBox b (fun _ : Fin 1 => v) (D • v) :=
    ⟨fun _ => D,fun _ => by simpa using hd,by simp [ev]⟩
  have ht : IBox b W (-ev W c) :=
    ⟨fun i => -c i,fun i => by simpa using hc i,by simp [ev]⟩
  rw [sub_eq_add_neg]
  apply mem_tests (by omega) _ (hu.append ht)
  intro i
  induction i using Fin.addCases with
  | left j => rw [Fin.append_left]; exact hv
  | right j => rw [Fin.append_right]; exact hw j

theorem track_relation {φ : Character V} {v : V} {W : Fin e → V} {D : ℕ} {c : Fin e → ℤ}
    (hd : D ≤ 2^b) (hc : ∀ i, (c i).natAbs ≤ 2^b)
    (he : D • code φ Q v = ∑ i, c i * code φ Q (W i)) :
    Track φ Q (D • v - ev W c) 0 ((e+1)*2^b) := by
  have hv := (track_code φ Q v).mul (D:ℤ)
  rw [natCast_zsmul,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ D),
    mul_one,← nsmul_eq_mul] at hv
  have hw := Track.ev (fun i => track_code φ Q (W i)) zero_le_one hc
  have h := hv.sub hw
  rw [he,sub_self,mul_one] at h
  apply h.mono
  have h' : (D:ℝ) ≤ 2^b := by exact_mod_cast hd
  linarith only [h']

theorem small_relation {φ : Character V} {v : V}
    (hm : 4 ≤ m) (hb : b ≤ m) (he : e+1 ≤ m)
    (h : Track φ (period m) v 0 ((e+1)*2^b)) :
    ∃ z : ℤ, |φ v-z| ≤ 1/(16*testLimit m) := by
  obtain ⟨z,hz⟩ := h
  refine ⟨z,?_⟩
  have hp : (0:ℝ) < period m := Nat.cast_pos.mpr (period_pos m)
  rw [Int.cast_zero,zero_add,← mul_sub, abs_mul,abs_of_pos hp] at hz
  apply le_of_mul_le_mul_left _ hp
  apply hz.trans
  rw [mul_one_div, le_div_iff₀ (by unfold testLimit; positivity)]
  have he' : (e:ℝ)+1 ≤ 2^m := by exact_mod_cast he.trans Nat.lt_two_pow_self.le
  have hb' : (2:ℝ)^b ≤ 2^m := pow_le_pow_right₀ (by norm_num) hb
  have h₁ : (16:ℝ) ≤ 2^m :=
    (by norm_num : (16:ℝ) ≤ 2^4).trans (pow_le_pow_right₀ (by norm_num) hm)
  apply (mul_le_mul (mul_le_mul he' hb' (by positivity) (by positivity))
    (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (testLimit m)))
    (by positivity) (by positivity)).trans_eq
  rw [period,testLimit,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,← pow_add,← pow_add,← pow_add]
  congr 1
  omega

#print axioms anchors
#print axioms small_relation

theorem resolved_model {P : Fin d → V} {W : Fin e → V} {v : V}
    {D : ℕ} {c : Fin e → ℤ} (hp : 0 < D) (hd : D ≤ 2^b)
    (hc : ∀ i, (c i).natAbs ≤ 2^b)
    (h : Resolves P (16*m+d) (testLimit m) (D • v - ev W c)) :
    RBox (16*m+d+(2*m+b)) (Fin.append P W) v := by
  obtain ⟨k,hk,hl,z,hz,he⟩ := h
  have hD : k*D ≤ 2^(2*m+b) := by rw [pow_add]; exact Nat.mul_le_mul hl hd
  have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left (2*m+b) (16*m+d))
  have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right (16*m+d) (2*m+b))
  refine ⟨k*D,Fin.append z (fun i => (k:ℤ)*c i),Nat.mul_pos hk hp,hD.trans h₁,
    append_bound (fun i => (hz i).trans h₂)
      (fun i => (scale_bound (a := 2*m) hc hl i).trans h₁),?_⟩
  rw [ev_append,← ev_scale,← he,smul_sub,sub_add_cancel,mul_smul]

def padded (hd : e ≤ r) (W : Fin e → V) :=
  Function.extend (Fin.castLEEmb hd) W (fun _ => 0)

theorem pad_model {v : V} {W : Fin e → V} (hd : e ≤ r) (h : RBox b W v) :
    RBox b (padded hd W) v := by
  obtain ⟨D,z,hD,hd',hz,he⟩ := h
  let f := Fin.castLEEmb hd
  let c := Function.extend f z (fun _ => 0)
  have heq (i) : c (f i) = z i := f.injective.extend_apply _ _ _
  have hout (j) (hj : j ∉ Set.range f) : c j = 0 := Function.extend_apply' _ _ _ hj
  refine ⟨D,c,hD,hd',?_,he.trans ?_⟩
  · intro j
    by_cases hj : j ∈ Set.range f
    · obtain ⟨i,rfl⟩ := hj
      rw [heq]
      exact hz i
    · simp [hout j hj]
  · apply Fintype.sum_of_injective f f.injective
    · intro j hj
      rw [hout j hj,zero_smul]
    · intro i
      rw [heq,show padded hd W (f i) = W i from f.injective.extend_apply _ _ _]

def modelBits (n d r : ℕ) :=
  let m := scaleBits n d (r^5) (r+1)
  16*m + d + (2*m + r^5)

def Detects (φ : Character V) (S : Finset V) (P : Fin d → V) (n r : ℕ) :=
  let m := scaleBits n d (r^5) (r+1)
  ∀ v ∈ tests S (r^5) (r+1), ∀ z : ℤ, |φ v-z| ≤ 1/(16*testLimit m) →
    Resolves P (16*m+d) (testLimit m) v

theorem transfer_model {S : Finset V} {P : Fin d → V} {φ : Character V}
    (hr : 2 ≤ r) (hc : Detects φ S P n r) (q : H → V)
    (A : Finset H) (ha : ∀ x ∈ A, q x ∈ S)
    {U : Fin e → ℚ} (he : e ≤ r)
    (hf : ∀ x ∈ A, IBox r U (code φ (period (scaleBits n d (r^5) (r+1))) (q x) : ℚ)) :
    ∃ W : Fin (d+r) → V, ∀ x ∈ A, RBox (modelBits n d r) W (q x) := by
  let m := scaleBits n d (r^5) (r+1)
  let f := fun x => code φ (period m) (q x)
  obtain ⟨k,hk,X,D,hX,hD,hd,hc'⟩ := anchors (f := f) hr he hf
  let W := fun i => q (X i)
  refine ⟨padded (Nat.add_le_add_left hk d) (Fin.append P W),?_⟩
  intro x hx
  obtain ⟨c,hz,hrel⟩ := hc' x hx
  apply pad_model (Nat.add_le_add_left hk d)
  apply resolved_model (m := m) hD hd hz
  have hv := relation_mem (Nat.add_le_add_right hk 1) (ha x hx)
    (W := W) (fun i => ha _ (hX i)) hd hz
  have ht := track_relation (φ := φ) (Q := period m) (v := q x) (W := W) hd hz hrel
  have hm : 4 ≤ m := by unfold m scaleBits; omega
  have hb : r^5 ≤ m := by unfold m scaleBits; omega
  have h₁ : k+1 ≤ m := by unfold m scaleBits; omega
  obtain ⟨z,hh⟩ := small_relation hm hb h₁ ht
  exact hc _ hv z hh

#print axioms transfer_model
end Cyclic.Denom.Scalar
end
