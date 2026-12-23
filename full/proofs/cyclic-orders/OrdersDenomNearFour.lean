import OrdersDenomNearFourWords
import OrdersDenomNearFourRadix
import OrdersDenomNearFourCover

/-! Regular integer coordinates on prescribed differences.

Select an intermediate frame with small common denominator. The number
of cells needed to describe a rounded preimage is bounded by the initial
dissociation count. Independent projected axes give a separate rank
bound. Together these estimates permit the final radix decomposition. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open scoped Classical Pointwise
set_option autoImplicit false

namespace Anchor

theorem regular_words :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ {H : Type} [AddCommGroup H] [Fintype H] {d : ℕ}, d ≤ n →
      ∀ (S : Finset (Z d)) (f : H → Z d), (∀ x ∈ S-S, ∀ i, (x i).natAbs ≤ 2^n) →
      (∀ x, f x ∈ S-S) → Regular n f →
      ∃ (s : ℕ) (z : H → Z s) (w : Fin s → Z d), s ≤ C*n ∧
        (∀ x i, (z x i).natAbs ≤ 2^(C*n)) ∧ Regular (C*n) z ∧
        (∀ i, WordAt S (2^(C*n)) (w i)) ∧
        ∀ x, n.sqrt.factorial • f x = ∑ i, z x i • w i := by
  obtain ⟨C,_,split⟩ := radix 141 (by decide)
  refine ⟨C+70,by omega,?_⟩
  intro n hn H _ _ d hd S f hs hf hreg
  obtain ⟨m,u,h⟩ := frame hn hd hs
  choose v hv he using fun x => h.represent _ (hf x)
  obtain ⟨r,β,W,c,hr,hβ,hw,hprod,hc,hc',heq⟩ := coordinates hn hd h hreg hv he
  have hreg' : Regular (141*n) c := le_trans hc' (Nat.pow_le_pow_right
    (by decide : 0 < 2) (by omega : n ≤ 141*n))
  obtain ⟨s,i,a,z,hs',ha,hz,hz',hf'⟩ := split n hn (hr.trans (by omega)) W c hprod hc hreg'
  choose y hy hy' using fun j => lift_column hn h (hβ (i j)) (hw (i j)) (ha j)
  have hcn : C*n ≤ (C+70)*n := Nat.mul_le_mul_right _ (by omega)
  have hle := Nat.pow_le_pow_right (by decide : 0 < 2) hcn
  refine ⟨s,z,fun j => read u (y j),hs'.trans hcn,fun x j => (hz x j).trans hle,
    le_trans hz' hle,hy',?_⟩
  intro x
  exact (he x).trans (reassemble hy (heq x) (hf' x))

end Anchor

theorem anchors : Anchors := by
  intro A hA
  obtain ⟨C,hC,h⟩ := Anchor.regular_words
  refine ⟨C*(7*A),Nat.mul_pos hC (Nat.mul_pos (by decide) hA),?_⟩
  intro n hn H _ _ d hd T hT hreg S hs hsize
  let N := 7*(A*n)
  have hAn : 2 ≤ A*n := hn.trans (Nat.le_mul_of_pos_left _ hA)
  have hN : 2 ≤ N := by unfold N; omega
  obtain ⟨t,ht,he⟩ := Anchor.cover hreg hs hsize
  obtain ⟨r,z,w,hr,hz,hz',hw,hfit⟩ := h N hN (hd.trans (by unfold N; omega))
    S (fun x => T x - t x) (Anchor.diff_bound hT hs (by omega)) he
    (Anchor.cover_regular hreg ht)
  have hle : N ≤ C*N := Nat.le_mul_of_pos_left _ hC
  rw [Nat.mul_assoc C (7*A) n,Nat.mul_assoc 7 A n]
  refine ⟨r,N.sqrt.factorial,t,z,w,hr,Nat.factorial_pos _,
    (Anchor.factorial_le N).trans (Nat.pow_le_pow_right (by decide) hle),
    ht.trans (Nat.pow_le_pow_right (by decide)
      ((show 2*(A*n) ≤ N by unfold N;omega).trans hle)),hz,hz',hw,?_⟩
  intro x
  rw [← hfit x,smul_sub]
  abel

#print axioms Anchor.regular_words
#print axioms anchors
end Cyclic.Orders.NearFour
end
