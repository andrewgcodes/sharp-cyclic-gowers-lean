import SharpDenomSparseDefs
import Mathlib.Tactic.Ring

/-! Express each alternating part using its own row rank, then choose
one dilation for the whole family. No denominator bound is required. -/

noncomputable section
namespace Cyclic.Sharp.Sparse
open Finset
open scoped Classical Matrix
set_option autoImplicit false

variable {ι κ R : Type} {r : ℕ}
variable {C : ι → Matrix κ κ ℚ} {t : ι → ℕ}


variable [Fintype κ]

theorem row_factor (B : Matrix κ κ ℚ) (h : B.rank ≤ r) :
    ∃ a b : Fin r → κ → ℚ, ∀ j k, B j k = ∑ u, a u j * b u k := by
  let U := Submodule.span ℚ (Set.range B.row)
  let z (j : κ) : U := ⟨B.row j,Submodule.subset_span (Set.mem_range_self _)⟩
  let E := Module.finBasis ℚ U
  have hr : Module.finrank ℚ U ≤ r := B.rank_eq_finrank_span_row.ge.trans h
  let f := Fin.castLEEmb hr
  let a := fun u j => E.repr (z j) u
  let b := fun u => (E u).val
  refine ⟨Function.extend f a (fun _ => 0),Function.extend f b (fun _ => 0),?_⟩
  intro j k
  have he : B j k = ∑ u, a u j * b u k := by
    have hs := congrArg U.subtype (E.sum_repr (z j))
    rw [map_sum] at hs
    have hx := congrFun hs k
    rw [Finset.sum_apply] at hx
    exact hx.symm
  rw [he]
  apply Fintype.sum_of_injective f f.injective
  · intro u hu
    rw [Function.extend_apply' a _ _ hu]
    simp
  · intro u
    rw [f.injective.extend_apply,f.injective.extend_apply]

theorem clear_array {X : Type} [Fintype X] (f : X → ℚ) :
    ∃ m : ℕ, 0 < m ∧ ∀ q : ℕ, m ∣ q → ∀ x, ∃ a : ℤ, (a:ℚ) = q * f x := by
  refine ⟨∏ x, (f x).den,prod_pos (fun _ _ => Rat.den_pos _),?_⟩
  intro q hq x
  have hd : (f x).den ∣ q := (dvd_prod_of_mem (fun i => (f i).den) (mem_univ x)).trans hq
  obtain ⟨k,rfl⟩ := hd
  refine ⟨(f x).num*k,?_⟩
  rw [Int.cast_mul,Int.cast_natCast,Nat.cast_mul,mul_right_comm,Rat.den_mul_eq_num]

theorem clear_rows [Fintype ι] (a : ∀ i : ι, Fin (t i) → κ → ℚ) :
    ∃ m : ℕ, 0 < m ∧ ∀ q : ℕ, m ∣ q →
      ∃ a' : ∀ i, Fin (t i) → κ → ℤ, ∀ i u j, (a' i u j:ℚ) = q*a i u j := by
  obtain ⟨m,hp,h⟩ := clear_array (fun x : (Σ i, Fin (t i)) × κ => a x.1.1 x.1.2 x.2)
  refine ⟨m,hp,?_⟩
  intro q hq
  choose f hf using h q hq
  exact ⟨fun i u j => f (⟨i,u⟩,j),fun i u j => hf _⟩

theorem clear_matrix [Fintype ι] (C : ι → Matrix κ κ ℚ) :
    ∃ m : ℕ, 0 < m ∧ ∀ q : ℕ, m ∣ q →
      ∃ D : ι → Matrix κ κ ℤ, ∀ i j k, (D i j k : ℚ) = (q:ℚ)^2 * C i j k := by
  obtain ⟨m,hp,h⟩ := clear_array (fun x : ι × κ × κ => C x.1 x.2.1 x.2.2)
  refine ⟨m,hp,?_⟩
  intro q hq
  choose f hf using h (q^2) (hq.trans (dvd_pow_self q (by decide)))
  refine ⟨fun i => Matrix.of (fun j k => f (i,j,k)),?_⟩
  intro i j k
  rw [← Nat.cast_pow]
  exact hf (i,j,k)

/-- Up to the common multiplier q² the new cross term is precisely
the antisymmetrization of the input cross term. -/
theorem sparse [Fintype ι] (C : ι → Matrix κ κ ℚ) (t : ι → ℕ)
    (h : ∀ i, (C i - (C i)ᵀ).rank ≤ t i) : Nonempty (Data C t) := by
  choose a b hab using fun i => row_factor _ (h i)
  obtain ⟨u,hu,h₁⟩ := clear_rows a
  obtain ⟨v,hv,h₂⟩ := clear_rows (t := t) (fun i k j => b i k j/2)
  obtain ⟨w,hw,h₃⟩ := clear_matrix C
  let q := u*v*w
  obtain ⟨a',ha⟩ := h₁ q (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  obtain ⟨b',hb⟩ := h₂ q (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  obtain ⟨D,hD⟩ := h₃ q (dvd_mul_left _ _)
  have he (i j k) : (cross (a' i) (b' i) j k:ℚ) =
      ((q:ℚ)^2/2) * (C i - (C i)ᵀ) j k := by
    rw [hab, cross,Matrix.of_apply,Int.cast_sum,mul_sum]
    apply sum_congr rfl
    intro z _
    rw [Int.cast_mul,ha,hb]
    ring
  refine ⟨⟨q,by unfold q; positivity,a',b',D,hD,?_⟩⟩
  intro i
  ext j k
  apply Int.cast_injective (α := ℚ)
  simp only [Matrix.transpose_apply,Matrix.sub_apply,Int.cast_sub,he,hD]
  ring

#print axioms row_factor
#print axioms sparse

end Cyclic.Sharp.Sparse
end
