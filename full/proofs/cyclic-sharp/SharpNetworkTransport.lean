import SharpNetworkTransportKernel
import SharpNetworkTransportSelect

/-! Signed thick fibres on the original extension. The transported
kernel direction has label zero on the cover, so no change of section
is required even when its normalized label is nonzero. -/

noncomputable section
namespace Cyclic.Sharp.Thick
open Finset MeasureTheory Split Transport
open scoped Classical Matrix ENNReal
set_option autoImplicit false

theorem general_popular : GeneralStatement := by
  obtain ⟨C,hC,H⟩ := active_selected
  refine ⟨C+2,by omega,?_⟩
  intro d m n M f T V hn hr hf hu hs hle ht hT hmix
  obtain ⟨N,hN,⟨L⟩⟩ := padding M
  have hp := L.preserving
  have hq := L.preserving_symm
  have ha := Transport.phase L.equiv.symm hq hT
  have hb := Transport.base L.equiv.symm hq hp ht
  have hm := Transport.mixed_comp L.equiv.symm hq hp f T
  obtain ⟨W,hw,hW⟩ := H N (f ∘ L.equiv.symm) (T ∘ args L.equiv.symm) hn hr hN
    (hf.comp hq.measurable) (fun _ => hu _) (fun a => (L.sums hs hle a).1)
    (fun a => (L.sums hs hle a).2) hb ha (by rw [hm]; exact hmix)
  let U := L.enlarge V W
  have hV : V ⊆ U := fun _ h => mem_union_left _ (mem_union_left _ h)
  have hrow (i : Fin m) : M.row i ∈ U :=
    mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
  have hax (i : Fin d) (hi : i.val < M.rank) : L.pull (Pi.single i 1) ∈ U :=
    mem_union_right _ (mem_image_of_mem _ (mem_union_right _ (axis_mem hi)))
  have hk (w : Z d) (h : w ∈ W) : L.pull w ∈ U :=
    mem_union_right _ (mem_image_of_mem _ (mem_union_left _ h))
  have hle' : C*n ≤ (C+2)*n := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  refine ⟨U,hV,(L.enlarge_rank V W).trans ?_,hrow,?_⟩
  · rw [add_mul]
    omega
  intro u
  have hF := factors hrow
  let e := Product.equiv M u hF
  have he := Product.preserving_symm M u hF
  have hker (t : Torus (d-(freq U).rank)) :
      e.symm (0,t) = Ext.lift M (u.realEquiv.symm (0,Ext.rep t),0) := kernel_lift u hF t
  obtain ⟨B,hB,hth⟩ := hW (L.kernelMap u) (L.measurable_kernelMap u)
    (fun t i hi => L.kernel_zero u (hax i hi) t) (fun w h => L.kernel_kills u (hk w h))
  have hsel := Selected.pullback L.equiv hp hq hB hle'
  obtain ⟨hS,hfin,hlo,hhi,hsg⟩ := hsel
  refine ⟨Product.reduced M u,e,Product.preserving M u hF,he,hker,Product.equiv_base M u hF,
    L.equiv ⁻¹' B,hS,hfin,hlo,hhi,hsg,?_⟩
  apply fibre_of_shifts _ e he.measurable hS
  intro x hx
  have hs' : {t | x + e.symm (0,t) ∈ L.equiv ⁻¹' B} =
      {t | L.equiv x + Ext.mk N (L.kernelMap u t) 0 ∈ B} := by
    ext t
    simp only [Set.mem_ofPred_eq,Set.mem_preimage,map_add,hker,L.equiv_kernel u hN hax]
  rw [hs']
  exact (eps_antitone hle').trans (hth _ hx)

#print axioms general_popular

end Cyclic.Sharp.Thick
end
