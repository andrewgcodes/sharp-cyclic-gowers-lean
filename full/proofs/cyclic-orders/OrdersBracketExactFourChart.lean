import OrdersBracketExactFourHit

/-! A common multiplier for all lattice vectors in all short coordinates.
The long digits may be moderate. The multiplier costs only three times
the original visible bit budget. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r s d m n A B C t : ℕ}

namespace Rechart
open ShortGrid
variable [NeZero p] {Y : ZMod p → Vec r} {S : ZMod p → Prop}

omit [NeZero p] in
lemma sum_small {b : Fin r → Vec r} (hr : r ≤ n)
    (hb : ∀ i, ‖b i‖ ≤ eps (m+5*n)) :
    (∑ i, ((2^(3*n)*1:ℕ):ℝ) * ‖b i‖) ≤ eps (m+n) := by
  apply (sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (hb i)
    (Nat.cast_nonneg (2^(3*n)*1)))).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hu : (r:ℝ) ≤ 2^n := by exact_mod_cast hr.trans Nat.lt_two_pow_self.le
  apply (mul_le_mul_of_nonneg_right hu
    (mul_nonneg (Nat.cast_nonneg _) (eps_pos _).le)).trans_eq
  rw [Nat.mul_one,Nat.cast_pow,Nat.cast_ofNat,eps,eps,
    show m+5*n = n+(3*n+(m+n)) by omega,pow_add,pow_add (2:ℝ) (3*n)]
  field_simp

theorem common {χ : Fin r → ZMod p} (hY : Lifts n Y) (hs : StableGrid n Y)
    (hS : eps n ≤ Cube.pr S) (hχ : ∀ x, (x,Y x) ∈ graph χ)
    {b : Fin r → Vec r} (hb : ∀ i, b i ∈ lattice χ)
    (hn : ∀ i, ‖b i‖ ≤ eps (m+5*n)) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^(3*n) ∧
      ∀ z : Coeff r, q • combine b z ∈ localSpan S Y m := by
  obtain ⟨E,hE,he⟩ := hit hY hs hS hχ m
  choose u hu using fun i => mem_lattice.mp (hb i)
  obtain ⟨q,hq,hq',hw⟩ := simultaneous hE he hu (J := fun _ => 1) (M := fun _ => 1)
    (R := 1) (fun _ => le_rfl) (fun _ => le_rfl) (sum_small hY.size hn)
  refine ⟨q,hq,hq',fun z => word_mem (hw (∑ i, (z i).natAbs) z ?_)⟩
  intro i
  rw [Nat.cast_one,mul_one,← Int.natCast_natAbs]
  exact Nat.cast_le.mpr (single_le_sum (f := fun j => (z j).natAbs)
    (fun _ _ => Nat.zero_le _) (mem_univ i))

structure Chart (m n : ℕ) (S : ZMod p → Prop) (Y : ZMod p → Vec r)
    (W : ZMod p → Vec s) where
  q : ℕ
  lower : 1 ≤ q
  upper : q ≤ 2^(3*n)
  b : Fin s → Vec r
  T : Vec s →ₗ[ℝ] Vec s
  z : ZMod p → Coeff s
  read : ∀ x i, T (W x) i = z x i
  bound : ∀ x i, |(z x i:ℝ)| ≤ (2:ℝ)^(m+9*n)
  small : ∀ x, q • (Y x - combine b (z x)) ∈ localSpan S Y m

theorem chart (hY : Lifts n Y) (hs : StableGrid n Y) (hS : eps n ≤ Cube.pr S)
    (m : ℕ) : Nonempty (Chart m n S Y Y) := by
  obtain ⟨χ,hχ⟩ := graph_lifts hY
  obtain ⟨b,h,D,hh,hd,he,_,hb⟩ := basis χ
  let k := m+5*n
  let β := fun i => if ‖b i‖ ≤ eps k then b i else 0
  have hβ (i) : β i ∈ lattice χ := by
    unfold β
    split
    · exact mem_lattice.mpr ⟨_,hh i⟩
    · exact Submodule.zero_mem _
  have hn (i) : ‖β i‖ ≤ eps k := by
    unfold β
    split
    · assumption
    · rw [norm_zero]; exact (eps_pos _).le
  obtain ⟨q,hq,hq',hgen⟩ := common (m := m) hY hs hS hχ hβ hn
  choose c hc using fun x => hd _ (mem_lattice.mpr ⟨x,hχ x⟩)
  let z := fun x i => if ‖b i‖ ≤ eps k then 0 else c x i
  let T : Vec r →ₗ[ℝ] Vec r := LinearMap.pi fun i =>
    if ‖b i‖ ≤ eps k then 0 else (LinearMap.proj i).comp D
  refine ⟨⟨q,hq,hq',b,T,z,?_,?_,?_⟩⟩
  · intro x i
    by_cases h : ‖b i‖ ≤ eps k <;> simp [T,z,h,hc]
  · intro x i
    unfold z
    split
    · simp
    · next hl =>
      rw [← hc]
      have h₁ := dual_bound hY hb i x
      have h₂ := (mul_le_mul_of_nonneg_left (le_of_not_ge hl) (abs_nonneg _)).trans h₁
      apply le_of_mul_le_mul_right _ (eps_pos k)
      apply h₂.trans_eq
      rw [eps,show m+9*n = n*4+k by unfold k; omega,pow_add,pow_mul]
      field_simp
  intro x
  have heq : Y x - combine b (z x) = combine β (c x) := by
    rw [sub_eq_iff_eq_add,combine_apply,combine_apply,← sum_add_distrib]
    conv_lhs => rw [he (Y x)]
    apply sum_congr rfl
    intro i _
    rw [hc,Int.cast_smul_eq_zsmul]
    by_cases h : ‖b i‖ ≤ eps k <;> simp only [z,β,h,↓reduceIte,zero_smul,smul_zero,
      add_zero,zero_add]
  rw [heq]
  exact hgen _

#print axioms common
#print axioms chart
end Rechart
end Cyclic.Orders.NearFour.Exact
end
