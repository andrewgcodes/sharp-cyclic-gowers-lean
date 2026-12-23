import OrdersCoefficientsNearFourGridDefs

/-! A minimal coordinate set determining all selected labels. Every
retained coordinate has a pair differing at exactly this coordinate
after the other, redundant, coordinates have been discarded. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric.Grid
open Finset
open Sharp (eps)
open scoped Classical
set_option autoImplicit false
variable {n d J : ℕ} {S : Grid n d → Prop} {T : Finset (Fin d)}

def Determines (S : Grid n d → Prop) (T : Finset (Fin d)) : Prop :=
  ∀ a, S a → ∀ b, S b → (∀ i ∈ T, a i = b i) → a = b

theorem Determines.size (h : Determines S T) (hS : eps J ≤ Cube.pr S) :
    (d-T.card)*n ≤ J := by
  let U := univ.filter S
  let f := fun a : U => fun i : T => a.val i
  have hi : Function.Injective f := by
    intro a b he
    exact Subtype.ext (h _ (mem_filter.mp a.property).2 _ (mem_filter.mp b.property).2
      (fun i hi => congrFun he ⟨i,hi⟩))
  have hc : U.card ≤ (2^n)^T.card := by
    simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using
      Fintype.card_le_of_injective f hi
  have hU : (2^n)^d ≤ U.card * (2:ℕ)^J := by
    rw [eps,Cube.pr,Law.unif_prob,div_le_div_iff₀ (by positivity) (by positivity),one_mul] at hS
    change (Fintype.card (Fin d → Fin (2^n)):ℝ) ≤ (U.card:ℝ) * 2^J at hS
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hS
    exact_mod_cast hS
  have hle := hU.trans (Nat.mul_le_mul_right (2^J) hc)
  rw [← pow_mul,← pow_mul,← pow_add,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at hle
  rw [Nat.mul_comm, Nat.mul_sub]
  omega

structure Probes (S : Grid n d → Prop) (T : Finset (Fin d)) where
  a : T → Grid n d
  b : T → Grid n d
  left : ∀ i, S (a i)
  right : ∀ i, S (b i)
  diagonal : ∀ i, a i i ≠ b i i
  off : ∀ i j : T, j ≠ i → a i j = b i j

theorem probes (hS : eps J ≤ Cube.pr S) :
    ∃ T : Finset (Fin d), (d-T.card)*n ≤ J ∧ Nonempty (Probes S T) := by
  let F := univ.filter (Determines S)
  have hf : F.Nonempty := by
    exact ⟨univ,mem_filter.mpr ⟨mem_univ _,fun a _ b _ h => funext fun i => h i (mem_univ _)⟩⟩
  obtain ⟨T,hT,hmin⟩ := exists_min_image F Finset.card hf
  have ht := (mem_filter.mp hT).2
  have hex (i : T) :
      ∃ a b, S a ∧ S b ∧ a i ≠ b i ∧ ∀ j : T, j ≠ i → a j = b j := by
    have he : ¬Determines S (T.erase i.val) := by
      intro hu
      exact (card_erase_lt_of_mem i.property).not_ge
        (hmin _ (mem_filter.mpr ⟨mem_univ _,hu⟩))
    unfold Determines at he
    push Not at he
    obtain ⟨a,ha,b,hb,hc,hn⟩ := he
    have hne : a i ≠ b i := by
      intro e
      apply hn
      apply ht _ ha _ hb
      intro j hj
      by_cases h : j = i.val
      · exact h.symm ▸ e
      exact hc j (mem_erase.mpr ⟨h,hj⟩)
    exact ⟨a,b,ha,hb,hne,fun j h => hc j (mem_erase.mpr
      ⟨fun e => h (Subtype.ext e),j.property⟩)⟩
  choose a b ha hb hd ho using hex
  exact ⟨T,ht.size hS,⟨⟨a,b,ha,hb,hd,ho⟩⟩⟩

theorem small_dimension {h C : ℕ} (hn : 2 ≤ n) (hh : h*n ≤ J) (hJ : J^2 ≤ C*n^3) :
    h^2 ≤ C*n := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n^2 from Nat.pow_pos (by omega))
  rw [← mul_pow]
  exact (Nat.pow_le_pow_left hh _).trans (hJ.trans_eq (by ring))

#print axioms probes
#print axioms small_dimension
end Cyclic.Orders.NearFour.Metric.Grid
end
