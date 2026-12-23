import OrdersDescentPacking

/-! A fixed rational relation, valid simultaneously on every low-degree labelling. -/

noncomputable section
namespace Cyclic.Orders
open Finset
open scoped Classical BigOperators
set_option autoImplicit false

namespace Packing
variable {d k m : ℕ}

def row (k : ℕ) (w : Word d) : ↥(monomials d k) → ℚ :=
  fun s => if s.val ⊆ w then 1 else 0

theorem evaluate {V : Type} [AddCommGroup V] [Module ℚ V] {c : Word d → V}
    (hc : ∀ s, k ≤ s.card → c s = 0) (w : Word d) :
    (∑ s ∈ w.powerset, c s) = ∑ s : ↥(monomials d k), row k w s • c ↑s := by
  let f := fun s : Word d => if s ⊆ w then c s else 0
  calc
    _ = ∑ s, f s := by
      have he : w.powerset = univ.filter (fun s => s ⊆ w) := by ext; simp
      rw [he, sum_filter]
    _ = ∑ s ∈ monomials d k, f s := by
      refine (sum_subset (subset_univ _) ?_).symm
      intro s _ h
      have hs : k ≤ s.card := le_of_not_gt fun h' => h (mem_filter.mpr ⟨mem_univ s, h'⟩)
      simp [f, hc s hs]
    _ = _ := by
      rw [sum_subtype (monomials d k) (p := fun s => s ∈ monomials d k) (fun _ => Iff.rfl) f]
      refine sum_congr rfl fun s _ => ?_
      by_cases hs : s.val ⊆ w <;> simp [row, f, hs]

theorem vanishes (w : Fin m → Word d) (a : Fin m → ℚ)
    (hz : ∑ i, a i • row k (w i) = 0)
    {V : Type} [AddCommGroup V] [Module ℚ V] (q : Word d → V)
    (h : low k q) : ∑ i, a i • q (w i) = 0 := by
  obtain ⟨c, hc, he⟩ := h
  simp only [he, evaluate hc, Finset.smul_sum, smul_smul]
  rw [sum_comm]
  refine sum_eq_zero fun s _ => ?_
  rw [← Finset.sum_smul]
  have hzs := congrFun hz s
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hzs
  rw [hzs, zero_smul]

theorem null_vector (w : Fin m → Word d) (hm : (monomials d k).card < m) :
    ∃ a : Fin m → ℚ, (∑ i, a i • row k (w i)) = 0 ∧ ∃ i, a i ≠ 0 := by
  have hh : ¬ LinearIndependent ℚ (fun i => row k (w i)) := by
    intro h
    have he := h.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_pi, Fintype.card_coe] at he
    exact (not_le.mpr hm) he
  rw [Fintype.linearIndependent_iff] at hh
  push Not at hh
  exact hh

theorem restrict_support (hk : 1 ≤ k) {w : Fin m → Word d} (hw : spread w)
    (a : Fin m → ℚ) (hz : ∑ i, a i • row k (w i) = 0) (ha : ∃ i, a i ≠ 0) :
    ∃ l, Nonempty (Code k d l) := by
  let S : Finset (Fin m) := univ.filter (fun i => a i ≠ 0)
  let e := (Fintype.equivFin S).symm
  have key : ∑ i, a (e i) • row k (w (e i)) = 0 := by
    let f : Fin m → ↥(monomials d k) → ℚ := fun i => a i • row k (w i)
    calc
      _ = ∑ i : S, f i := Equiv.sum_comp e (fun j : S => f j)
      _ = ∑ i ∈ S, f i := (sum_subtype S (p := fun i => i ∈ S) (fun _ => Iff.rfl) f).symm
      _ = ∑ i, f i := by
        refine sum_subset (subset_univ S) ?_
        intro i _ hi
        have hai : a i = 0 := by simpa [S] using hi
        simp [f, hai]
      _ = 0 := hz
  have hn : 2 ≤ Fintype.card S := by
    rw [Fintype.card_coe]
    by_contra! h
    obtain ⟨i, hi⟩ := ha
    have his : i ∈ S := mem_filter.mpr ⟨mem_univ _, hi⟩
    have hz' := congrFun hz (⟨∅, by simp [monomials]; omega⟩ : ↥(monomials d k))
    simp [row] at hz'
    rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => by
      by_contra hne
      have hjs : j ∈ S := mem_filter.mpr ⟨mem_univ _, hne⟩
      exact hj (card_le_one.mp (by omega : S.card ≤ 1) j hjs i his))] at hz'
    exact hi hz'
  refine ⟨Fintype.card S, ⟨⟨fun i => w (e i), ?_, fun i => a (e i), ?_, hn, ?_⟩⟩⟩
  · exact fun i j hij => hw _ _ fun he => hij (e.injective (Subtype.ext he))
  · exact fun i => (mem_filter.mp (e i).property).2
  · intro V _ _ q hq
    exact vanishes (fun i => w (e i)) (fun i => a (e i)) key q hq

end Packing

open Packing in
theorem code (k : ℕ) (hk : 1 ≤ k) :
    ∃ d m, 6*k+10 ≤ d+1 ∧ Nonempty (Code k d m) := by
  obtain ⟨n, hn, hm⟩ := room k
  obtain ⟨w, hw⟩ := pack hm
  obtain ⟨a, hz, ha⟩ := null_vector w (Nat.lt_succ_self (monomials (3*n) k).card)
  obtain ⟨m, hc⟩ := restrict_support hk hw a hz ha
  exact ⟨3*n, m, hn, hc⟩

#print axioms code
end Cyclic.Orders
end
