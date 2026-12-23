import OrdersWalkBoundTotal

/-! Count sums of unscaled terms using the actual
length of their presentation, without a factor for the number
of repeated entries. -/
noncomputable section
namespace Cyclic.Orders.Joint.Walks
open Finset Balls
open NearFour.Metric.Record (margin margin_eq mulBase budget)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {j u m n l s d t e : ℕ}



open Denom.Exact (IBox ev)
open Capacity (offsets offsets_card in_offsets)
open Menu (eval cost)
open Spread (Cost)

lemma sum_ibox {P : Fin d → ℝ} {x : ℝ} (h : Packing.Sum (IBox s P) (2^(2*n)) x) :
    IBox (2*n+s) P x := by
  obtain ⟨r,U,z,hU,hz,rfl⟩ := h
  choose w hw hu using hU
  let f : Fin r → ℤ := fun i => z i
  have hf : cost f ≤ 2^(2*n) := by simp only [cost,f,Int.natAbs_natCast];exact hz
  refine ⟨_,Corners.eval_bound hw hf,?_⟩
  let L := (NearFour.Anchor.read P).toAddMonoidHom
  have he : U = fun i => L (w i) := funext fun i => by
    rw [hu]; exact (NearFour.Anchor.read_apply P _).symm
  calc
    ∑ i, z i • U i = eval U f := by simp only [eval,f,natCast_zsmul]
    _ = L (eval w f) := by rw [he,Menu.eval_map]
    _ = ev P (eval w f) := NearFour.Anchor.read_apply P _

theorem count (n s : ℕ) (P : Fin d → ℝ) :
    Cost n ((2*n+s+2)*d) (IBox s P) := by
  refine ⟨(offsets d (2*n+s)).image (ev P),card_image_le.trans offsets_card,?_⟩
  intro x hx
  obtain ⟨z,hz,rfl⟩ := sum_ibox hx
  apply mem_image_of_mem
  apply in_offsets
  intro i
  rw [Int.abs_eq_natAbs]
  exact_mod_cast hz i

#print axioms count
end Cyclic.Orders.Joint.Walks
end
