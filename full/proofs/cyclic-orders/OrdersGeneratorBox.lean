import OrdersGenerator
import DenomExactBox

/-! A small integral presentation yields short generators from
the actual set. For real targets the single multiplier is absorbed
after the selection of the generators. -/
noncomputable section
namespace Cyclic.Orders.Joint.Short
open Finset Function
open NearFour.Exact
open NearFour.Exact.DenomGrid (select_values toggle bits_lcm)
open NearFour.Anchor (Free read read_apply input relation)
open NearFour (Vec)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

open Denom.Exact
open NearFour.Anchor (box card_box mem_box)
variable {G : Type} [AddCommGroup G] {S : Set G} {d n b r : ℕ}

lemma count_words (P : Fin d → G) (hs : ∀ x ∈ S, IBox b P x) (L : ℕ) :
    ∃ T : Finset G, sums L S ⊆ T ∧ T.card ≤ (2*(L*2^b)+1)^d := by
  refine ⟨(box d (L*2^b)).image (ev P),?_,card_image_le.trans (card_box ..).le⟩
  intro x hx
  obtain ⟨f,hf,he⟩ := (sums_iff x).mp hx
  choose z hz hv using fun i => hs _ (hf i)
  refine mem_image.mpr ⟨∑ i, z i,mem_box.mpr ?_,?_⟩
  · intro j
    rw [Finset.sum_apply]
    refine (Int.natAbs_sum_le ..).trans ?_
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
      sum_le_sum (s:=univ) (fun i _ => hz i j)
  rw [← he,ev]
  simp_rw [hv,ev,Finset.sum_apply,sum_smul]
  exact sum_comm

theorem box_generators (A : ℕ) (hn : 2 ≤ n) (h₀ : 0 ∈ S) (P : Fin d → G)
    (hs : ∀ x ∈ S, IBox (A*n) P x) (hd : (A+7)*d+1 ≤ (2^n)^3) :
    ∃ m ≤ (A+7)*d, ∃ (u : Fin m → G) (D : ℕ), 1 ≤ D ∧ D ≤ 2^(2*n) ∧
      (∀ i, u i ∈ sums (2^n) S) ∧ ∀ x ∈ S, IBox (8*n) u (D • x) := by
  obtain ⟨T,hT,hc⟩ := count_words P hs ((2^n)^5)
  have hk : 4 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have he : T.card ≤ (2^n)^((A+7)*d) := by
    rw [pow_mul]
    apply hc.trans
    apply Nat.pow_le_pow_left
    rw [← pow_mul,← pow_add,← pow_mul,show n*(A+7)=n*5+A*n+2*n by ring]
    rw [pow_add 2 (n*5+A*n) (2*n)]
    have h₂ : 4 ≤ (2:ℕ)^(2*n) := hk.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have h₁ : 1 ≤ (2:ℕ)^(n*5+A*n) := Nat.one_le_two_pow
    have := Nat.mul_le_mul_left ((2:ℕ)^(n*5+A*n)) h₂
    omega
  obtain ⟨m,hm,u,D,hD,hD',hu,hw⟩ := generators hk h₀ hd T hT he
  refine ⟨m,hm,u,D,hD,?_,hu,fun x hx => ?_⟩
  · rw [mul_comm 2 n,pow_mul]
    exact hD'
  obtain ⟨z,hz,he⟩ := hw x hx
  refine ⟨z,?_,he.trans (read_apply ..)⟩
  rw [Nat.mul_comm 8 n,pow_mul]
  exact hz

theorem real_box [Module ℝ G] (hn : 2 ≤ n) (h₀ : 0 ∈ S) (hr : r+1 ≤ (2^n)^3)
    (T : Finset G) (ht : sums ((2^n)^5) S ⊆ T) (hc : T.card ≤ (2^n)^r) :
    ∃ m ≤ r, ∃ P : Fin m → G, ∀ x ∈ S, IBox (8*n) P x := by
  obtain ⟨m,hm,u,D,hD,_,_,h⟩ :=
    generators (Nat.pow_le_pow_right (by decide : 0 < 2) hn) h₀ hr T ht hc
  refine ⟨m,hm,fun i => (D:ℝ)⁻¹ • u i,?_⟩
  intro x hx
  obtain ⟨z,hz,he⟩ := h x hx
  refine ⟨z,?_,?_⟩
  · rw [Nat.mul_comm 8 n,pow_mul]
    exact hz
  have hD' : (D:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [read_apply] at he
  rw [ev]
  simp_rw [smul_comm (z _) ((D:ℝ)⁻¹),← smul_sum,← he,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hD']

#print axioms box_generators
#print axioms real_box
end Cyclic.Orders.Joint.Short
end
