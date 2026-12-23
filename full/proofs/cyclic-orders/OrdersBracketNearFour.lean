import OrdersBracketNearFourDigits

/-! Uniform short lattice lemma. The reduced basis and the short axes
are fixed before the partition is specified. The same multiplier at
a partition then works at every requested coefficient radius. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset
open Sharp (eps)
open scoped Classical
set_option autoImplicit false
variable {p r n A B : ℕ}

namespace ShortGrid
variable [NeZero p] {Y : ZMod p → Vec r}

theorem split_at (hn : 1 ≤ n) (hY : Lifts n Y) (hs : StableGrid n Y) :
    Nonempty (GridSplit n (16*n) Y) := by
  let K := 2^n
  have hK : 2 ≤ K := Nat.le_self_pow (by omega) _
  have hr : r ≤ K := hY.size.trans Nat.lt_two_pow_self.le
  have hpow : K^16 = 2^(16*n) := by unfold K; rw [← pow_mul,Nat.mul_comm]
  obtain ⟨χ,hχ⟩ := graph_lifts hY
  obtain ⟨b,h,D,hh,hd,he,hp,hb⟩ := basis χ
  obtain ⟨T,δ,hT,hreg,hlin,hδ,hdecomp⟩ := digits hY hK rfl
    (fun x => hd _ (mem_lattice.mpr ⟨x,hχ x⟩)) he hp hb
  let J (i : Fin r) := stride K ‖b i‖
  let M (i : Fin r) := K^10 * J i
  let β (i : Fin r) := col K (b i)
  have hJ (i : Fin r) : 1 ≤ J i := stride_pos (hp i)
  refine ⟨⟨T,δ,combine b,β,mask b K D,M,?_,?_,hlin,?_,hδ,hdecomp,?_⟩⟩
  · intro x i
    refine (hT x i).trans ?_
    exact_mod_cast ((Nat.pow_le_pow_right (by omega : 0 < K) (by decide : 9 ≤ 16)).trans
      hpow.le)
  · exact (show (Cube.values (defect T)).card ≤ 2^n from hreg).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  · intro i
    exact Nat.mul_pos (by positivity) (hJ i)
  intro I tag ht
  obtain ⟨E,hE,hu⟩ := useful hχ hs ht
  let g (i : Fin r) := if ‖b i‖ ≤ radius K then h i else 0
  have hg (i : Fin r) : (g i,β i) ∈ graph χ := by
    unfold g β col
    split
    · exact hh i
    · exact (graph χ).zero_mem
  have hsize : (∑ i, ((K*K*J i:ℕ):ℝ) * ‖β i‖) ≤ eps n := by
    have hj := box_radius hp hK hr
    unfold eps
    exact hj.trans_eq (by simp [K])
  obtain ⟨q,hq₀,hq,hcan⟩ := simultaneous hE hu hg hJ
    (M := M) (R := K^10) (fun _ => le_rfl) hsize
  have huq : K*K ≤ 2^(16*n) := by
    rw [← hpow,← sq]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  refine ⟨q,hq₀,hq.trans huq,fun H hH z hz => ?_⟩
  have hl := (length_bound hK hr hH).trans_eq (congrArg (H * ·) hpow)
  exact ((hcan H z hz).mono hl).witness

end ShortGrid

theorem grid_split : ShortLattice := by
  intro A hA
  refine ⟨16*A,by omega,?_⟩
  intro n hn p r _ Y hY hs
  rw [Nat.mul_assoc]
  exact ShortGrid.split_at (Nat.mul_pos hA (by omega)) hY hs

#print ShortLattice
#print axioms ShortGrid.split_at
#print axioms grid_split
end Cyclic.Orders.NearFour
end
