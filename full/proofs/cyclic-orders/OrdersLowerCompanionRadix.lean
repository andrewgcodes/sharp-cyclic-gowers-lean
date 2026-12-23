import OrdersLowerCompanionPaper
import Mathlib.Algebra.Polynomial.Roots

/-! Every sufficiently large integer radix gives the scalar
obstruction. For each bounded coefficient pattern, a single nonzero
witness would force the radix to be a root of a nonzero polynomial. -/
noncomputable section
namespace Cyclic.Orders.Companion
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {r K k : ℕ} {H : Type} [Fintype H]

namespace Packing
open Polynomial

def position (r R : ℕ) (i : Fin r) : ℤ := (R:ℤ)^i.val

def polynomial (v : Fin r → ℚ) := ∑ i, Polynomial.C (v i) * X^i.val

lemma coeff_position (v : Fin r → ℚ) (i : Fin r) : (polynomial v).coeff i.val = v i := by
  simp [polynomial,finsetSum_coeff,Fin.val_inj]

lemma eval_position (v : Fin r → ℚ) (R : ℕ) :
    (polynomial v).eval (R:ℚ) = dot (position r R) v := by
  simp [polynomial,eval_finsetSum,dot,Fintype.linearCombination_apply,position]

theorem large_radix {I : Type} [Fintype I] (P : I → (Fin r → ℚ) → Prop) :
    ∃ L : ℕ, ∀ R : ℕ, L < R → ∀ i,
      (∀ v, P i v → dot (position r R) v = 0) → ∀ v, P i v → v = 0 := by
  have hex (i) : ∃ v, (∃ u, P i u ∧ u ≠ 0) → P i v ∧ v ≠ 0 := by
    by_cases h : ∃ u, P i u ∧ u ≠ 0
    · obtain ⟨u,hu⟩ := h
      exact ⟨u,fun _ => hu⟩
    exact ⟨0,fun he => (h he).elim⟩
  choose v hv using hex
  let roots := univ.biUnion fun i => (polynomial (v i)).roots.toFinset
  refine ⟨roots.sup (fun x => ⌈x⌉₊),?_⟩
  intro R hR i h u hu
  by_contra hn
  obtain ⟨hp,hne⟩ := hv i ⟨u,hu,hn⟩
  have hpoly : polynomial (v i) ≠ 0 := by
    intro he
    apply hne
    funext j
    rw [← coeff_position (v i) j,he,coeff_zero]
    rfl
  have hm : (R:ℚ) ∈ roots := by
    refine mem_biUnion.mpr ⟨i,mem_univ _,Multiset.mem_toFinset.mpr ((mem_roots hpoly).mpr ?_)⟩
    rw [IsRoot.def,eval_position]
    exact h _ hp
  have hle := le_sup (f := fun x : ℚ => ⌈x⌉₊) hm
  exact hR.not_ge (by simpa using hle)

end Packing

theorem VectorExample.radix [AddCommGroup H] {C : ℝ} {A : H → Prop} {q : H → Fin r → ℤ}
    (h : VectorExample k C K A q) (hC : 1 ≤ C) (hK : 0 < K)
    (hA : 0 < (univ.filter A).card) :
    ∃ L : ℕ, ∀ R : ℕ, L < R →
      ScalarExample k C K A (fun x => ∑ j, (R:ℤ)^j.val * q x j) := by
  let U := univ.filter A
  let N := ⌈sideLimit C U.card K⌉₊
  obtain ⟨L,hL⟩ := Packing.large_radix (Packing.test (N := N) q)
  refine ⟨L,fun R hR => ?_⟩
  let w := Packing.position r R
  let f := fun x => Packing.pack w (q x)
  have eq : (fun x => ∑ j, (R:ℤ)^j.val * q x j) = f := by
    funext x
    simp [f,w,Packing.position,Packing.pack,Fintype.linearCombination_apply,mul_comm]
  rw [eq]
  have hm : 0 < (U.image f).card := card_pos.mpr ((card_pos.mp hA).image f)
  have hN : sideLimit C (U.image f).card K ≤ (N:ℝ) :=
    (sideLimit_mono hC hK hm card_image_le).trans (Nat.le_ceil _)
  refine ⟨(fun c hc => scalar_exact (Packing.pack w) (h.2.1 c hc)),?_⟩
  intro T hT hp d g B hb hg
  have hle : B ≤ N := Nat.cast_le.mp (hb.trans hN)
  refine (h.2.2 T hT hp).trans (Nat.cast_le.mpr (Packing.restricted q w (hL R hR) T d g ?_))
  intro x hx
  obtain ⟨z,hz,he⟩ := hg x hx
  exact ⟨z,fun i => (hz i).trans hle,he⟩


lemma CubeCount.positive [AddCommGroup H] {A : H → Prop} (h : CubeCount k K A) :
    0 < (univ.filter A).card := by
  have hp : 0 < Fintype.card H ^ (k+1) := by positivity
  have hc : 0 < (univ.filter (inside (d := k) A)).card :=
    Nat.pos_of_mul_pos_left (hp.trans_le h)
  obtain ⟨c,hc'⟩ := card_pos.mp hc
  exact card_pos.mpr ⟨slot ∅ c,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hc').2 ∅⟩⟩

/-- Arbitrarily large common scales. For the prime example every
sufficiently large scalar radix works for the given vector labels. -/
theorem sharpness_radix (k : ℕ) (hk : 2 ≤ k) (K₀ : ℝ) :
    ∃ K : ℝ, K₀ < K ∧ 2 ≤ K ∧ ∀ C : ℝ, 1 ≤ C →
      ∃ n b p r : ℕ, 0 < n ∧ 0 < r ∧ 4 ∣ b ∧ b^n < p ∧ p < 2*b^n ∧
      ∃ (hb : 0 < b) (hp : Nat.Prime p),
        letI : NeZero b := ⟨hb.ne'⟩
        letI : NeZero p := ⟨hp.ne_zero⟩
        (∃ (A : Finset (Fin n → ZMod b)) (q : ↥A → Fin r → ℤ), VectorOn k C K A q) ∧
        (∃ (A : Finset (ZMod p)) (q : ↥A → Fin r → ℤ),
          VectorOn k C K A q ∧ ∃ L : ℕ, ∀ R : ℕ, L < R →
            ScalarOn k C K A (fun x => ∑ j, (R:ℤ)^j.val * q x j)) := by
  obtain ⟨K,hgt,hK,h⟩ := sharpness_uniform k hk ⌈K₀⌉₊
  have ht : K₀ < (K:ℝ) := (Nat.le_ceil K₀).trans_lt (Nat.cast_lt.mpr hgt)
  have hk' : 1 ≤ k := by omega
  have hK' : 0 < K := by omega
  refine ⟨K,ht,by exact_mod_cast hK,?_⟩
  intro C hC
  obtain ⟨n,b,p,r,hn,hr,h4,hlo,hhi,hb,hp,hEx⟩ := h C hC
  let _ : NeZero b := ⟨hb.ne'⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨⟨A,q,hq⟩,⟨B,v,_,hv,_⟩⟩ := hEx
  obtain ⟨L,hL⟩ := hv.radix hC hK' hv.1.positive
  exact ⟨n,b,p,r,hn,hr,h4,hlo,hhi,hb,hp,⟨_,_,hq.restrict hk' hK'⟩,
    ⟨_,_,hv.restrict hk' hK',L,fun R hR => (hL R hR).restrict hk'⟩⟩

#print axioms Packing.large_radix
#print axioms VectorExample.radix
#print axioms sharpness_radix
end Cyclic.Orders.Companion
end
