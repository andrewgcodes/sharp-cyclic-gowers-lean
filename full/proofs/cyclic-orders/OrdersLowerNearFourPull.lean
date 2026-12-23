import OrdersLowerNearFourPullBounds
import OrdersPeel

/-! Pull back the shared observation statement from a finite character
group. Both partitions are preserved on the embedded set. Their
difference words lift exactly by the choice of modulus. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Pull
open Sharp (Z eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

theorem shared_of_finite (h : FiniteShared) : Shared := by
  obtain ⟨C,N,hC,hfin⟩ := h
  intro A ha
  let B := N+C+A+10
  refine ⟨C*B,Nat.mul_pos hC (by unfold B;omega),?_⟩
  intro n d hn hd I J X Y _ _ S hs hsum hb p q E he u v hu hv
  let m := B*n
  have hm : B ≤ m := Nat.le_mul_of_pos_right _ (by omega)
  have hA : A*n ≤ m := Nat.mul_le_mul_right _ (by unfold B;omega)
  have hn' : 2 ≤ m := by unfold B at hm;omega
  have hN : N ≤ m := by unfold B at hm;omega
  have hc : C+A+4 ≤ m := by unfold B at hm;omega
  let M := modulus C A m
  let _ : NeZero M := ⟨(modulus_pos _ _ _).ne'⟩
  have hvol : Real.log (Fintype.card (Dual M d)) ≤ (m:ℝ)^3 := volume hc (hd.trans hA)
  have hsize : (2^(A*n)+2^(A*n))+2^(C*m)*(2^(A*n)+2^(A*n)) < M := no_wrap hn' hA
  let f := code M d
  have hinj : Set.InjOn f S := code_injOn hb ((Nat.le_add_right _ _).trans_lt hsize)
  let r := Function.invFunOn f (S : Set (Z d))
  have hr (x) (hx : x ∈ S) : r (f x) = x := hinj.leftInvOn_invFunOn hx
  have hcard : (S.image f).card = S.card := card_image_of_injOn hinj
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hA
  have hdbl : (S.image f + S.image f).card ≤ 2^m*(S.image f).card := by
    rw [hcard]
    exact (sumset_card f S).trans (hsum.trans (Nat.mul_le_mul_right _ hpow))
  have hu' (i : I) : ((S.image f).image (u i ∘ r)).card ≤ 2^m :=
    (partition_card f S r hr (u i)).trans ((hu i).trans hpow)
  have hv' (j : J) : ((S.image f).image (v j ∘ r)).card ≤ 2^m :=
    (partition_card f S r hr (v j)).trans ((hv j).trans hpow)
  obtain ⟨T,hT,hret,E',hE',hp,hword⟩ := hfin hn' hN hvol (S.image f)
    (hs.image f) hdbl p q E ((eps_le hA).trans he) (fun i => u i ∘ r) (fun j => v j ∘ r)
      hu' hv'
  rw [hcard] at hret
  let U := S.filter fun x => f x ∈ T
  have huT : T.card ≤ U.card := preimage_card f hT
  have hid : C*B*n = C*m := mul_assoc _ _ _
  refine ⟨U,filter_subset _ _,?_,E',hE',?_,?_⟩
  · rw [hid]
    exact hret.trans (Nat.mul_le_mul_left _ huT)
  · rw [hid]
    exact hp
  intro z hz x hx y hy
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  rw [hid]
  exact pull_word r hr hb hsize (u z.1) (v z.2) hx hy (hword z hz _ hx' _ hy')

#print axioms shared_of_finite
end Cyclic.Orders.NearFour
end
