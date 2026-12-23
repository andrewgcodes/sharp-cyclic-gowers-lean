import OrdersMomentsReduce

/-! The full positive-depth common-list step, uniformly for every fixed
order, rank and exponent of the prime-power group. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube Nil
open scoped Classical BigOperators
set_option autoImplicit false

open Sharp (eps)

namespace Reduce
variable {k d e L M a b : ℕ}

lemma small_of_cost {η : ℝ} (hη : 0 ≤ η) {C : ℕ} (hs : C*η ≤ 1)
    (hc : 1 / Moments.radius k ≤ C) : η ≤ Moments.radius k := by
  have hh := (mul_le_mul_of_nonneg_right hc hη).trans hs
  rw [one_div,inv_mul_le_iff₀ (Moments.radius_pos k),mul_one] at hh
  exact hh

lemma loss_le {η : ℝ} (hη : 0 ≤ η) {C : ℕ} (hc : 1 + 4 * loss k ≤ C) :
    η + loss k * (4*η) ≤ C*η := by
  linarith only [mul_le_mul_of_nonneg_right hc hη]

def allowanceBits (e k L : ℕ) := L + (1+2*(k+1))^e

lemma cost_exponent (e k r m : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ 1 / Moments.radius k ≤ C ∧ 1 + 4 * loss k ≤ C ∧
      ∀ L : ℕ, 2 ≤ L →
      totalSize e k ((allowanceBits e k L)^r) ((allowanceBits e k L)^m) (allowanceBits e k L) ≤
        L^C := by
  obtain ⟨s,_,hs⟩ := size_rate e k r m
  have hm : MSize.Poly (allowanceBits e k) := MSize.linear.add (MSize.const _)
  obtain ⟨C,hC,hb,hg⟩ := (hm.pow s).raise (max (1/Moments.radius k) (1+4*loss k))
  exact ⟨C,hC,(le_max_left _ _).trans hb,(le_max_right _ _).trans hb,
    fun L hL => (hs _ (hL.trans (Nat.le_add_right L _))).trans (hg L hL)⟩

end Reduce

open Reduce

set_option maxHeartbeats 750000 in
theorem common_faces {e k a b : ℕ} (he : 1 ≤ e) (_hk : 1 ≤ k)
    (hprev : Exact (e-1) a b) : CommonFaces e k a b := by
  obtain ⟨r,_,hweak⟩ := weak_lower e k a b he hprev
  obtain ⟨m,_,hp⟩ := prepare e (e+k+1) a b he hprev
  obtain ⟨C,hC,hsmall,hloss,hsize⟩ := cost_exponent e k r m
  refine ⟨C,hC,?_⟩
  intro L hL
  let B := allowanceBits e k L
  have hB : L ≤ B := Nat.le_add_right _ _
  have hI : Fintype.card (Arguments e k) ≤ B := (code_card e k).trans (Nat.le_add_left _ _)
  obtain ⟨P,hP⟩ := hweak B (hL.trans hB)
  obtain ⟨Q,hQ⟩ := hp B (hL.trans hB)
  refine ⟨max P Q,?_⟩
  intro p _ hlarge η hη hs U hu g hg
  have hd : U.card ≤ B := hu.1.trans hB
  have hf (j) : NP e B (list U j) := ((hu.2 _ (list_mem U j)).mono hB)
  obtain ⟨D,hD,hready⟩ := hQ ((le_max_right _ _).trans hlarge) hd hf
  obtain ⟨z,hz,hgood⟩ := encode (F := U) e k g L
  have h₀ := (eps_pos L).le.trans hη
  have h₁ (c) := (hz c).weaken le_rfl hB
  have hout : Output e k (totalSize e k (B^r) (B^m) B) g (η + loss k * (4*η)) := by
    refine reduction (R := B^r) hd hI hf h₁ hgood ((eps_le hB).trans hη)
      (small_of_cost h₀ hs hsmall) hg hD hready ?_
    intro l w hw ht
    exact hP ((le_max_left _ _).trans hlarge) hd hf (w := w) hw (three_card hI) ht
  exact hout.mono (hsize L hL) (loss_le h₀ hloss)

#print axioms common_faces
end Cyclic.Orders.Agreement
end
