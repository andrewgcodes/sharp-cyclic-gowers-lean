import OrdersMeetSum

/-! Construct a bounded family directly from integer
anchors. The auxiliary lifts are ordinary integer functions and their
linear readout is the identity. -/
noncomputable section
namespace Cyclic.Orders.Joint.Meet
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open Denom.Exact (IBox)
open Cyclic.Orders.NearFour
open Cyclic.Orders.NearFour.Anchor (realZ)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {n p j r m d b l e k : ℕ} [NeZero p]



variable {s : ℕ} {T : ZMod p → Fin r → ℤ} {S : Finset (Fin r → ℤ)}

def Bounded (Y : ZMod p → Vec r) (B : AxisFamily n Y) := ∀ i, B.M i ≤ 2^n

def Supports (T : ZMod p → Fin r → ℤ) (S : Finset (Fin r → ℤ)) (k : ℕ)
    (B : AxisFamily n (lift T)) :=
  ∀ {X Y : Type} (f : ZMod p → X) (g : ZMod p → Y),
    (∀ v ∈ S-S, WordSplit k T f g v) →
    ∀ i m, m ≤ B.M i → WordSplit n (lift T) f g (m • B.v i)

theorem axes {D : ℕ} {w : Fin s → Fin r → ℤ} {z : ZMod p → Fin s → ℤ}
    {t : ZMod p → Fin r → ℤ}
    (hD : 1 ≤ D) (hd : D ≤ 2^b) (hz : Digits.Tuple b z)
    (ht : (Cube.values t).card ≤ 2^b)
    (hw : ∀ i, ∃ m ≤ 2^b, ∃ u : Fin m → Fin r → ℤ, (∀ j, u j ∈ S-S) ∧ w i = ∑ j, u j)
    (he : ∀ x, D • T x = D • t x + ∑ i, z x i • w i)
    (hn : b+1+(b+k) ≤ n) :
    ∃ B : AxisFamily n (lift T), Bounded _ B ∧ Supports T S k B := by
  have hb : b ≤ n := by omega
  obtain ⟨f,hf⟩ := PairProof.encode t (ht.trans (PairProof.power_mono hb))
  refine ⟨⟨s,hz.1.trans hb,fun _ => 2^(b+1),fun _ => Nat.one_le_two_pow,
    fun i => realZ (w i),D,hD,hd.trans (PairProof.power_mono hb),s,lift z,
    lifts (hz.mono hb),LinearMap.id,f,?_⟩,?_,?_⟩
  · intro x y hxy
    refine ⟨z x-z y,?_,?_,?_⟩
    · intro i
      rw [Pi.sub_apply,pow_succ,mul_two]
      exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (hz.2.1 x i) (hz.2.1 y i))
    · intro i
      change ((z x i-z y i:ℤ):ℝ) = (z x i:ℝ) - (z y i:ℝ)
      exact Int.cast_sub _ _
    have hq : D • (T x - T y) = ∑ i, (z x-z y) i • w i := by
      rw [smul_sub,he,he,hf x y hxy,add_sub_add_left_eq_sub]
      simp only [Pi.sub_apply,sub_smul,sum_sub_distrib]
    simpa only [lift,map_nsmul,map_sub,map_sum,map_zsmul] using congrArg (realZ (m:=r)) hq
  · intro i
    exact PairProof.power_mono (show b+1 ≤ n by omega)
  intro X Y f g h i a ha
  obtain ⟨m,hm,u,hu,heq⟩ := hw i
  have hx := add_words u (fun j => h _ (hu j)) hm
  rw [← heq] at hx
  exact EventChain.widen (scale_word hx (show a ≤ 2^(b+1) from ha)) hn

#print axioms axes
end Cyclic.Orders.Joint.Meet
end
