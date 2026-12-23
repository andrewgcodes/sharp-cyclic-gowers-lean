import OrdersLayersAllInput
import OrdersPromoteRepair

/-! Transfer from the repaired all-input cochain without enlarging
its exceptional set. All rational certificates are resourced in the
original alphabet. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Coefficients Denom.Exact Moments Moves
open scoped Classical
set_option autoImplicit false

namespace Moves
variable {H V : Type} [Fintype H] [AddCommGroup V] {A n : ℕ}

theorem repair_source {r R : H → V} (hr : (Cube.values r).card ≤ 2^n)
    (h : ∀ c, ShortSum (Set.range r) A (R c)) :
    (Cube.values R).card ≤ 2^(width A n) ∧
      ∀ x ∈ Cube.values R, Uses (A*2) (Cube.values r) x := by
  obtain ⟨S,hS,hin,hs⟩ := short_alphabet _ hr A
  have he : (Cube.values r : Set V) = Set.range r := by
    ext x
    simp [Cube.values]
  have hu : Cube.values R ⊆ S := by
    intro x hx
    obtain ⟨c,_,rfl⟩ := mem_image.mp hx
    exact hin _ (by rw [he]; exact h c)
  exact ⟨(card_le_card hu).trans hS,fun x hx => hs x (hu hx)⟩

end Moves

theorem metric_cochain_of_global (k a b : ℕ) (hg : CoarseGlobal k) (hf : Filling.Statement k) :
    MetricCochain k a b := by
  obtain ⟨A,hA,repair⟩ := cochain_repair k
  obtain ⟨G,F,_,_,all⟩ := integrate k a b hg hf
  obtain ⟨C,hC,ha,bud⟩ := Moves.budget A G F
  refine ⟨C,hC,?_⟩
  intro n hn
  obtain ⟨P,hP⟩ := all (width A n) (width_ge hA hn)
  refine ⟨P,?_⟩
  intro p hp hlarge V _ _ B hB D η hη hs r hr hsplit hπ
  have hl := loss_le ha hη
  obtain ⟨R,hR,hπ',hclose,hsrc⟩ := repair B hB hη (hl.trans hs) r hsplit hπ
  obtain ⟨hd,hsrc'⟩ := repair_source hr hsrc
  obtain ⟨T,d,U,hu,ht,hU,hT,he⟩ := hP hlarge B hB R hd hR hπ'
  have hbound := bud (n := n) hn
  refine ⟨T,d,U,hu.trans hbound.base,ht.trans (Nat.pow_le_pow_right (by decide) hbound.base),
    fun i => hbound.transfer hsrc' (hU i),fun x => hbound.transfer hsrc' (hT x),?_⟩
  refine (Cube.pr_mono ?_).trans (hclose.trans hl)
  intro c hbad hgood
  exact hbad (hbound.transport hgood (he c))

theorem terminal_alphabet_of_global (k a b : ℕ) (hg : CoarseGlobal k) :
    TerminalAlphabet k a b := Moves.terminal k a b hg

#print axioms metric_cochain_of_global
#print axioms terminal_alphabet_of_global
end Cyclic.Orders.Agreement
end
