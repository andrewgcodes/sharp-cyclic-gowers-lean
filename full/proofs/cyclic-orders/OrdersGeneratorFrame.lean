import OrdersGeneratorOrder

/-! Choose the independent family from actual short sums. The
counting condition is required only on sums of length K^5. -/
noncomputable section
namespace Cyclic.Orders.Joint.Short
open Finset Function
open NearFour.Exact
open NearFour.Exact.DenomGrid (select_values toggle bits_lcm)
open NearFour.Anchor (Free read read_apply input relation)
open NearFour (Vec)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

variable {G : Type} [AddCommGroup G] {K m R : ℕ} {S : Set G}

theorem free_bound {u : Fin m → G} (hf : Free K u)
    (hu : ∀ i, u i ∈ sums K S) (h₀ : 0 ∈ S)
    (hm : m ≤ K^3) (T : Finset G) (ht : sums (K^5) S ⊆ T) :
    (K+1)^m ≤ T.card := by
  let F := fun z : Fin m → Fin (K+1) => read u (input K z)
  have hh (z) : F z ∈ T := by
    refine ht ?_
    unfold F
    rw [read_apply]
    have he (i) (_ : i ∈ univ) : input K z i • u i ∈ sums (K*K) S := by
      rw [sums_mul]
      change ((z i).val:ℤ) • u i ∈ _
      rw [natCast_zsmul]
      have he := sums_point (hu i) (z i).val
      exact sums_order (sums_null h₀ _) (Nat.le_of_lt_succ (z i).isLt) he
    have hb := sums_mem univ (fun i => input K z i • u i) he
    rw [card_univ,Fintype.card_fin,← sums_mul] at hb
    exact sums_order h₀ ((Nat.mul_le_mul_right (K*K) hm).trans_eq (by ring)) hb
  have h := card_le_card_of_injOn F (s:=univ) (t:=T)
    (fun z _ => hh z) (fun _ _ _ _ e => hf e)
  simpa using h

structure Frame (K : ℕ) (S : Set G) (u : Fin m → G) : Prop where
  mem : ∀ i, u i ∈ sums K S
  get : ∀ e ∈ sums K S, ∃ d : ℕ, 1 ≤ d ∧ d ≤ K ∧
    ∃ z : Fin m → ℤ, (∀ i, (z i).natAbs ≤ K) ∧ d • e = read u z

theorem frame (hK : 2 ≤ K) (h₀ : 0 ∈ S) (hr : R+1 ≤ K^3)
    (T : Finset G) (ht : sums (K^5) S ⊆ T) (hc : T.card ≤ K^R) :
    ∃ m ≤ R, ∃ u : Fin m → G, Frame K S u := by
  let F := fun m => ∃ u : Fin m → G, (∀ i, u i ∈ sums K S) ∧ Free K u
  let M := (range (R+1)).filter F
  have hm : M.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),Fin.elim0,
    fun i => Fin.elim0 i, fun _ _ _ => Subsingleton.elim _ _⟩⟩
  obtain ⟨m,hmem,hmax⟩ := exists_max_image M id hm
  obtain ⟨hh,u,hu,hf⟩ := mem_filter.mp hmem
  have hle := Nat.le_of_lt_succ (mem_range.mp hh)
  refine ⟨m,hle,u,hu,?_⟩
  intro e he
  refine relation hf ?_
  intro h
  have ha : ∀ i, (Fin.cons e u : Fin (m+1) → G) i ∈ sums K S := by
    intro i
    cases i using Fin.cases with
    | zero => exact he
    | succ i => simpa using hu i
  have hb := (free_bound h ha h₀ (by omega) T ht).trans hc
  have hlt := (Nat.pow_le_pow_iff_right (by omega : 1 < K)).mp
    ((Nat.pow_le_pow_left (Nat.le_succ K) (m+1)).trans hb)
  exact Nat.not_succ_le_self m (hmax (m+1) (mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le hlt),_,ha,h⟩))

#print axioms frame
end Cyclic.Orders.Joint.Short
end
