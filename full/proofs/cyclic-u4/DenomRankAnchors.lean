import DenomRankExact

/-! Keep only the pivot rank for the rounded observation. The original
error list is a fixed initial segment and is never padded or copied. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Denom.Rank
open Counting Cube Exact
open Partners.Rank (Mixed Individual RowCoverRank RowsRank)
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {a b c d e k L n r s C : ℕ} {K : ℝ}

open Scalar

omit [AddCommGroup H] [Fintype H] in
theorem small_anchors {A : Finset H} {f : H → ℤ} {P : Fin e → ℚ}
    (hr : 2 ≤ r) (hd : e ≤ r) (h : ∀ x ∈ A, IBox r P (f x : ℚ)) :
    ∃ k ≤ e, ∃ (X : Fin k → H) (D : ℕ), (∀ i, X i ∈ A) ∧ 0 < D ∧ D ≤ 2^(r^5) ∧
      ∀ x ∈ A, ∃ c : Fin k → ℤ, (∀ i, (c i).natAbs ≤ 2^(r^5)) ∧
        D • f x = ∑ i, c i * f (X i) := by
  have h₁ (x : A) : ∃ z : Fin e → ℤ, (∀ i, (z i).natAbs ≤ 2^r) ∧
      (f x : ℚ) = ∑ j, z j • P j := h x x.property
  choose z hz he using h₁
  obtain ⟨p⟩ := Short.exists_pivot z hz
  have hb := Short.bound_le hr hd (le_refl (2^r))
  refine ⟨p.k,p.le,fun i => (p.row i).val,p.D,fun i => (p.row i).property,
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

omit [AddCommGroup H] [Fintype H] in
theorem transfer {S : Finset V} {P : Fin d → V} {φ : Character V}
    (hr : 2 ≤ r) (hc : Detects φ S P n r) (q : H → V)
    (A : Finset H) (ha : ∀ x ∈ A, q x ∈ S)
    {U : Fin e → ℚ} (he : e ≤ b) (hb : b ≤ r)
    (hf : ∀ x ∈ A, IBox r U (obs φ q n d r x : ℚ)) :
    ∃ W : Fin b → V, ∀ x ∈ A, RBox (modelBits n d r) (Fin.append P W) (q x) := by
  let m := scaleBits n d (r^5) (r+1)
  obtain ⟨k,hk,X,D,hX,hD,hd,hc'⟩ := small_anchors (f := obs φ q n d r) hr (he.trans hb) hf
  let W := fun i => q (X i)
  have hkb := hk.trans he
  have hkr := hkb.trans hb
  refine ⟨padded hkb W,?_⟩
  intro x hx
  obtain ⟨c,hz,hrel⟩ := hc' x hx
  apply pad_right hkb
  apply resolved_model (m := m) hD hd hz
  have hv := relation_mem (Nat.add_le_add_right hkr 1) (ha x hx)
    (W := W) (fun i => ha _ (hX i)) hd hz
  have ht := track_relation (φ := φ) (Q := period m) (v := q x) (W := W) hd hz hrel
  have hm : 4 ≤ m := by unfold m scaleBits; omega
  have h₁ : r^5 ≤ m := by unfold m scaleBits; omega
  have h₂ : k+1 ≤ m := by unfold m scaleBits; omega
  obtain ⟨z,hh⟩ := small_relation hm h₁ h₂ ht
  exact hc _ hv z hh

theorem integers (hex : ExactBound C)
    (A : H → Prop) (f : H → ℤ) (n L : ℕ) (K : ℝ)
    (hn : 2 ≤ n) (hL : 1 ≤ L) (hLn : L ≤ n) (hk : 2 ≤ K) (hkl : K ≤ 2^L)
    (hs : Cyclic.symbols A f ≤ 2^n) (hc : size H^4/K ≤ cubeCount A f) :
    Result A (fun x => (f x:ℚ)) K C (C*L^2) (n^C) := by
  apply hex H ℚ A (fun x => (f x:ℚ)) n L K hn hL hLn hk hkl
    ((comp_symbols A f (fun i => (i:ℚ))).trans hs)
  apply hc.trans
  apply num_mono
  rintro ⟨x,a,b,c⟩ ⟨ha,hf⟩
  refine ⟨ha,?_⟩
  simp only [cubeZero,Cube.deriv] at hf ⊢
  exact_mod_cast hf

#print axioms transfer
#print axioms integers
end Cyclic.Denom.Rank
end
