import NetworkDilationDelta
import NetworkDilationDensity
import DenomExact

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Network.Dilation
open Counting
open Cube (values defects len pr)
set_option autoImplicit false

variable {H G V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup G] [AddCommGroup V]
variable {d k r n m T p e : ℕ} {B : ℚ}

open Cube (delta plane defect cubeCount)
variable {K L j c : ℕ}

theorem cube_supply (f : H → V) (h : cnt (delta f) ≤ K) (hk : 0 < K) :
    size H^4 / (K:ℝ)^2 ≤ cubeCount (fun _ => True) f := by
  let P := fun s t : H × H => plane f t.1 s.1 s.2 = plane f t.2 s.1 s.2
  have hm (s : H × H) : (size H / K)^2 ≤ num (P s) := by
    let g := fun x => plane f x s.1 s.2 - plane f 0 s.1 s.2
    have hg : cnt g ≤ K := by
      apply le_trans _ h
      apply card_values
      intro x
      have e := Cube.value_mem (delta f) (x,-x,s.1,s.2)
      rw [Cube.delta_planes,add_neg_cancel] at e
      exact e
    obtain ⟨A,a,hA,_,he⟩ := large_atom g hg
    have h₁ : size H / K ≤ len A := by
      rw [div_le_iff₀ (by positivity),mul_comm]
      unfold size len
      exact_mod_cast hA
    have h₂ : (len A)^2 ≤ num (P s) := by
      rw [sq,← Cube.len_prod]
      unfold len num
      apply Nat.cast_le.mpr
      apply card_le_card
      intro u hu
      obtain ⟨hx,hy⟩ := mem_product.mp hu
      exact mem_filter.mpr ⟨mem_univ _,sub_left_injective ((he _ hx).trans (he _ hy).symm)⟩
    exact (pow_le_pow_left₀ (div_nonneg (size_nonneg _) (by positivity)) h₁ _).trans h₂
  have he : size H^4 / (K:ℝ)^2 ≤ num (fun t : (H×H) × H×H => P t.1 t.2) := by
    rw [num_pairs P]
    apply le_trans _ (sum_le_sum (s := univ) (fun s _ => hm s))
    rw [sum_const,card_univ,nsmul_eq_mul]
    change _ ≤ size (H×H) * _
    rw [size_prod,div_pow,← mul_div_assoc]
    exact le_of_eq (by ring)
  rw [← Cube.valid_count]
  apply he.trans
  apply num_inj (fun t => (t.2.1,t.2.2-t.2.1,t.1.1,t.1.2))
  · rintro ⟨⟨b,c⟩,x,y⟩ h
    refine ⟨fun _ => trivial,(Cube.delta_zero f x (y-x) b c).mp ?_⟩
    rw [Cube.delta_planes,add_sub_cancel,sub_eq_zero]
    exact h
  · rintro ⟨⟨b,c⟩,x,y⟩ ⟨⟨b',c'⟩,x',y'⟩ _ _ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,h,rfl,rfl⟩ := e
    rw [sub_left_injective h]

def cubeBits (n j : ℕ) := n*(2*j)+n*12
def rowLoss (n c : ℕ) := (n*12)*c+1
def cubeRank (n j c : ℕ) := (cubeBits n j)^c

def ExactDilation (c : ℕ) :=
  ∀ (H V : Type) [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
    (q : H → V) (n j : ℕ), 2 ≤ n → cnt (delta q) ≤ 2^n →
    ∃ k ≤ cubeRank n j c, ∃ (P : Fin k → V) (A : Finset (H×H)),
      Fintype.card (H×H) ≤ 2^((n*12)*c)*A.card ∧
      ∀ x ∈ A, Word (2^(cubeRank n j c)) P (C (2^j) q x)

theorem exact_dilation (rows : Denom.Exact.Rows) : ∃ c, ExactDilation c := by
  obtain ⟨c,h⟩ := Denom.Exact.exact_cubes rows
  refine ⟨c,?_⟩
  intro H V _ _ _ _ q n j hn hq
  have hα : Cyclic.symbols (fun _ => True) (C (2^j) q) ≤ 2^(cubeBits n j) := by
    unfold Cyclic.symbols
    rw [filter_true]
    have h' := C_count q hq (by positivity) j
    unfold cnt values at h'
    rw [← pow_mul] at h'
    exact h'.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have hδ : size (H×H)^4 / (2:ℝ)^(n*12) ≤ cubeCount (fun _ => True) (C (2^j) q) := by
    have hh := cube_supply _ (delta_C q hq (2^j)) (by positivity)
    push_cast at hh
    rw [← pow_mul,← pow_mul] at hh
    exact hh
  have h₁ : 2 ≤ cubeBits n j := by unfold cubeBits; omega
  have h₂ : (2:ℝ) ≤ 2^(n*12) := le_self_pow₀ (by norm_num) (by omega)
  have h₃ : (2:ℝ)^(n*12) ≤ 2^(cubeBits n j) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _)
  obtain ⟨k,hk,P,A,hA,he⟩ := h (H×H) V (fun _ => True) _ _ _ h₁ h₂ h₃ hα hδ
  refine ⟨k,hk,P,A,?_,fun x hx => (he x hx).2⟩
  rw [div_le_iff₀ (by positivity),mul_comm,← pow_mul] at hA
  unfold size len at hA
  exact_mod_cast hA

#print axioms cube_supply
#print axioms exact_dilation

end Cyclic.Network.Dilation
end
