import OrdersPartnersNearFourAux
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open Sharp (eps Z)
open scoped Pointwise
open Cube (pr)
open Kernel in
theorem shared_event (h : Shared) : SharedEvent := by
  intro A ha
  obtain ⟨C,hC,h⟩ := h (A+1) (by omega)
  refine ⟨A+1+C,by omega,?_⟩
  intro n d hn hd Ω I J X Y _ _ _ _ _ _ S hs hsum hb i j hi E he u v hu hv
  let R := fun w => (i w,j w)
  let p := Law.unif Ω
  have hu' : p.map R = (Law.unif I).prod (Law.unif J) := joint_uniform _ hi
  have hle : A*n ≤ (A+1)*n := Nat.mul_le_mul_right _ (by omega)
  have hδ : eps ((A+1)*n) + eps ((A+1)*n) ≤ p.probability E := by
    apply le_trans _ he
    have hl := eps_mono (show A*n+1 ≤ (A+1)*n by rw [add_mul]; omega)
    have hstep : eps (A*n+1) + eps (A*n+1) = eps (A*n) := by rw [eps_mul]; norm_num [eps]; ring
    exact (add_le_add hl hl).trans_eq hstep
  obtain ⟨Q,hq,hR⟩ := over_fibres p R E _ hδ
  rw [hu'] at hq
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hle
  obtain ⟨T,hT,hsize,Q',hq',hq'',hword⟩ := h hn (hd.trans hle) S hs
    (hsum.trans (Nat.mul_le_mul_right _ hpow)) (fun x hx l => (hb x hx l).trans hpow)
    _ _ Q hq u v (fun a => (hu a).trans hpow) (fun b => (hv b).trans hpow)
  have hpow' := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show C*n ≤ (A+1+C)*n by rw [add_mul]; omega)
  refine ⟨T,hT,hsize.trans (Nat.mul_le_mul_right _ hpow'),fun w => E w ∧ Q' (R w),
    fun _ hw => hw.1,?_,?_⟩
  · have hgood := hR Q' hq'
    rw [hu'] at hgood
    rw [add_mul,eps_mul]
    exact (mul_le_mul_of_nonneg_left hq'' (by unfold eps; positivity)).trans hgood
  intro w hw x hx y hy
  have hz : (0:Z d) ∈ partDiff S (u (i w)) ∪ partDiff S (v (j w)) := by
    obtain ⟨z,hz⟩ := hs
    exact mem_union_left _ (mem_partDiff.mpr ⟨z,hz,z,hz,rfl,sub_self _⟩)
  have hs := hword (i w,j w) hw.2 x hx y hy
  exact widen (x := x-y) hz hpow' hs

#print axioms split_formal
#print axioms shared_event
end Cyclic.Orders.NearFour
end
