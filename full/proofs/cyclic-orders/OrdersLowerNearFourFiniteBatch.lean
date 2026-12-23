import OrdersLowerNearFourFiniteDefs
import OrdersLowerNearFourMask
import OrdersFibreNearFourChannel
import OrdersPartnersNearFourMix
import OrdersBracketNearFourFourier

/-! Choose the observation channel and KL budget first, then set
the mask precision using the channel converse. The eventual number
of observations can still be increased without changing that budget. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Observation
open Finset
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

private lemma filter_le {X : Type} {f g : X → Prop} {df : DecidablePred f}
    {dg : DecidablePred g} {S : Finset X} (h : ∀ x, f x → g x) :
    (@Finset.filter X f df S).card ≤ (@Finset.filter X g dg S).card := by
  let _ := df
  let _ := dg
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1,h _ (mem_filter.mp hx).2⟩

theorem sampled (h : Kernel.Noise) : Sampled := by
  intro a ha
  obtain ⟨b,hb,hchannel⟩ := fourier_channel
  obtain ⟨C,hC,hnoise⟩ := h (2*b+1) (by omega)
  let L := b*(1+C)
  have hl : 1+C ≤ L := Nat.le_mul_of_pos_left _ hb
  have hA : 1 ≤ a+L+2 := by omega
  obtain ⟨d,hd,hmask⟩ := fourier_mask _ hA
  refine ⟨L+1,d,by omega,hd,?_⟩
  intro A hA'
  obtain ⟨n₀,h₀⟩ := hnoise A hA'
  refine ⟨n₀,?_⟩
  intro n hn hn'
  obtain ⟨m,r,hm,hr,hstep⟩ := h₀ n hn hn'
  refine ⟨m,hm,?_⟩
  intro G I J X Y _ _ _ _ hg hg' S hs hsum p q E he u v hu hv
  obtain ⟨N,hN,hcost,hbound⟩ := hchannel hn hg' S hs hsum
  have hr' : r ≤ 2^((a+L+2)*n) :=
    hr.trans (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ hA))
  let D := alphabet S u v
  let B := narrow (d*n) D
  choose V hsupport ht using fun i => hmask hn hr' hg' (D i)
  let W := fun i => convPow ((V i).dif (V i)) r
  have hmix : N.cost (((p.prod q).given E).bind W) ≤ ((2*b+1:ℕ):ℝ)*n := by
    apply Kernel.mixture (b := b) p q E he N W
    · intro i U hU
      apply hcost (u i) (hu i)
      intro w hw x hx y hy heq
      obtain ⟨j,hj⟩ := hU w hw
      exact hsupport (i,j) w hj _ (mem_union_left _
        (mem_partDiff.mpr ⟨x,hx,y,hy,heq,rfl⟩))
    · intro j U hU
      apply hcost (v j) (hv j)
      intro w hw x hx y hy heq
      obtain ⟨i,hi⟩ := hU w hw
      exact hsupport (i,j) w hi _ (mem_union_right _
        (mem_partDiff.mpr ⟨x,hx,y,hy,heq,rfl⟩))
  have hrd : N.rd N ≤ ((2*b+1:ℕ):ℝ)*n :=
    hN.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _))
  obtain ⟨Ω,hΩ,μ,F,R,P,hbatch,hdom,hkl,hhalf,hle⟩ :=
    hstep hg ((p.prod q).given E) N V hrd hmix
  refine ⟨Ω,hΩ,μ,F,R,hbatch,hdom,hkl.trans (Nat.cast_le.mpr ?_),hhalf.trans ?_⟩
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  apply Law.probability_mono
  intro f hf
  have hlow := hbound (P f) (C*n) (by rw [Nat.cast_mul]; exact hf)
  rw [show b*(n+C*n) = L*n by unfold L; ring] at hlow
  refine (Kernel.many_differences (a := a) hn S hs (P f) (R f) B hlow ?_).trans
    (Nat.mul_le_mul_left _ (filter_le ?_))
  · intro i hi w hw y
    exact (mul_le_mul_of_nonneg_left (hle f i hi y) (norm_nonneg _)).trans
      (ht i w hw y)
  intro y hy
  exact hy

#print axioms sampled
end Cyclic.Orders.NearFour.Observation
end
