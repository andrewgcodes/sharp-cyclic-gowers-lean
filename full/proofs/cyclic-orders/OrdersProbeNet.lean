import OrdersProbeSpan

/-! An entire subgroup of observable relations is covered by
one finite list of translates at the sum of the radii of a
basis. This counts a product over the basis, independent of the
word length or of the number of original relations. -/
noncomputable section
namespace Cyclic.Orders.Joint.Probe
open Finset
open Cube (pr)
open Sharp (eps)
open NearFour (Vec)
open NearFour.Metric (Close)
open Cyclic.Orders.Joint.Drift (Space step)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r n l : ℕ} [Fact (Nat.Prime p)] {U : Vec r} {W : Submodule ℝ (Vec r)} {D : ℝ}
variable {X : Type} {d : ℕ}

def Net (U : Vec r) (W : Submodule ℝ (Vec r)) (D : ℝ) (n : ℕ)
    (Q : X → ZMod p →+ Space U W) : Prop :=
  ∃ T : Finset (Space U W), T.card ≤ 2^n ∧
    ∀ {J : Type} [Fintype J] (g : J → X) (a : J → ZMod p),
      ∃ v ∈ T, Close (step U W) D ((∑ j, Q (g j) (a j))-v)

theorem net (hD : 0 ≤ D)
    (P : Fin d → ZMod p →+ Space U W)
    (Q : X → ZMod p →+ Space U W)
    (h : ∀ x, ∃ v, Q x = Drift.linear P v) (hq : ∀ x, Covered U W D n (Q x)) :
    Net U W (d*D) (d*n) Q := by
  obtain ⟨m,hm,f,hf⟩ := basis P Q h
  unfold Covered at hq
  choose c hc using fun i => hq (f i)
  let z := fun a : Fin m → Fin (2^n) => ∑ i, Q (f i) (c i (a i))
  refine ⟨univ.image z,card_image_le.trans ?_,?_⟩
  · rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by rw [mul_comm n];gcongr)
  intro J _ g a
  obtain ⟨b,hb⟩ := hf g a
  choose j hj using fun i => hc i (b i)
  refine ⟨z j,mem_image_of_mem z (mem_univ j),?_⟩
  rw [hb]
  unfold z
  rw [← sum_sub_distrib]
  have h' := Drift.close_sum _ hj
  rw [Fintype.card_fin] at h'
  exact h'.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hD)

theorem detected_net (hD : 0 ≤ D)
    (P : Fin d → ZMod p →+ Space U W) (S : Finset (ZMod p →+ Space U W))
    (Q : X → ZMod p →+ Space U W) (k : ZMod p)
    (h : ∀ x, ∃ v, Q x = Drift.linear P v)
    (hs : ∀ x, Q x ∈ S) (hk : ∀ q ∈ S, Detects U W D n q k)
    (hq : ∀ x, Close (step U W) D (Q x k)) :
    Net U W (d*(D+D)) (d*(n+1)) Q :=
  net (add_nonneg hD hD) P Q h (fun x => hk _ (hs x) (hq x))

#print axioms detected_net
end Cyclic.Orders.Joint.Probe
end
