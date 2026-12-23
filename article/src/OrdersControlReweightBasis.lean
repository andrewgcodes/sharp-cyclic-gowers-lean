import OrdersControlReweightDefs
import OrdersDenomQuotBasis

/-!
# A rational basis adapted to a decreasing family of subspaces

List a full basis of each layer in increasing order of the layer
index. Selecting independent columns from the end retains the span
of every final segment, including each prescribed layer.
-/
noncomputable section
namespace Cyclic.Orders.Nil.Reweight
open Finset Module
open scoped Classical
set_option autoImplicit false
variable {d s : ℕ} (P : ℕ → Submodule ℚ (VecQ d))

namespace ListBasis

abbrev Slot (s : ℕ) := Σ i : Fin s, Fin (finrank ℚ (P (i.val+1)))
def size (s : ℕ) := Fintype.card (Slot P s)

def wt (a : Slot P s) : ℕ := a.1.val+1
def point (a : Slot P s) : VecQ d := (finBasis ℚ (P (a.1.val+1)) a.2).val
def order (s : ℕ) : Fin (size P s) ≃ Slot P s :=
  let e := (Fintype.equivFin (Slot P s)).symm
  (Tuple.sort (fun i => wt P (e i))).trans e

def w (s : ℕ) (j : Fin (size P s)) := wt P (order P s j)
def v (s : ℕ) (j : Fin (size P s)) := point P (order P s j)

lemma mono (s : ℕ) : Monotone (w P s) :=
  Tuple.monotone_sort (fun j => wt P ((Fintype.equivFin (Slot P s)).symm j))

lemma pos (j : Fin (size P s)) : 1 ≤ w P s j := Nat.succ_pos _
lemma le (j : Fin (size P s)) : w P s j ≤ s := (order P s j).1.isLt

lemma mem (j : Fin (size P s)) : v P s j ∈ P (w P s j) :=
  (finBasis ℚ (P (w P s j)) (order P s j).2).property

lemma generate (hend : P (s+1) = ⊥) (hP : Antitone P) (n : ℕ) (hn : 1 ≤ n)
    (V : Submodule ℚ (VecQ d)) (hv : ∀ a, w P s a = n → v P s a ∈ V) :
    P n ≤ V := by
  by_cases h : n ≤ s
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    intro x hx
    let b := finBasis ℚ (P (i+1))
    have hs (j) : (b j).val ∈ V := by
      let a : Slot P s := ⟨⟨i,h⟩,j⟩
      have ht : w P s ((order P s).symm a) = i+1 := by rw [w,Equiv.apply_symm_apply];rfl
      have hu := hv _ ht
      rw [v,Equiv.apply_symm_apply] at hu
      exact hu
    have hsum := congrArg (P (i+1)).subtype (b.sum_repr ⟨x,hx⟩)
    rw [map_sum] at hsum
    change x ∈ V
    rw [← show _ = x from hsum]
    apply V.sum_mem
    intro j _
    rw [map_smul]
    exact V.smul_mem _ (hs j)
  exact (hP (show s+1 ≤ n by omega)).trans (by rw [hend];exact bot_le)

end ListBasis

theorem chart_exists (hP : Antitone P) (hend : P (s+1) = ⊥) (hone : P 1 = ⊤) :
    Nonempty (Chart P s) := by
  have hv : Submodule.span ℚ (Set.range (ListBasis.v P s)) = ⊤ := by
    apply top_unique
    rw [← hone]
    exact ListBasis.generate P hend hP 1 le_rfl _ fun a _ =>
      Submodule.subset_span (Set.mem_range_self _)
  obtain ⟨e,ι,b,hb,ht⟩ := TailBasis.select _ hv
  have he : d = e := by simpa only [finrank_fin_fun,Fintype.card_fin] using finrank_eq_card_basis b
  subst e
  refine ⟨⟨fun i => ListBasis.w P s (ι i),fun _ => ListBasis.pos P _,
    fun _ => ListBasis.le P _,(ListBasis.mono P s).comp ι.monotone,b.equivFun,?_,?_⟩⟩
  · intro i
    have h : b.equivFun.symm (Pi.single i 1) = b i := by
      rw [Basis.equivFun_symm_apply];simp [Pi.single_apply,ite_smul]
    rw [h,hb]
    exact ListBasis.mem P _
  intro n x hx i hi
  have hn := (ListBasis.pos P (ι i)).trans hi.le
  have h : P n ≤ (b.coord i).ker := by
    apply ListBasis.generate P hend hP n hn
    intro j hj
    exact ht i j ((ListBasis.mono P s).reflect_lt (hi.trans_eq hj.symm))
  exact h hx

#print axioms chart_exists
end Cyclic.Orders.Nil.Reweight
