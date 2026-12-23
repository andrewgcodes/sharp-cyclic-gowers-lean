import OrdersGowersExactFourExtract
import OrdersReturnExactFourInitial

/-! Real fourth-order uniformity to a common symmetric packet.
The original frequencies survive the two arithmetic restrictions.
Only after the analytic averaging is the singleton replaced by mass. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

namespace Test
variable {m r p a b n : ℕ} [NeZero p]
  {f : ZMod p → ℝ} {γ : Fin m → ZMod p} {χ : Fin r → ZMod p}
  {V : Index p → Form m} {D : Index p → Prop} {ξ : Index p → ZMod p}

lemma strong_single (ha : a ≤ n) (hb : b ≤ n)
    (hd : eps n ≤ Cube.pr D)
    (hm : ∀ h, D h → eps a ≤ freqMass f ![h.1,h.2] (ξ h))
    (hv : ∀ h, D h → Tracks γ χ (2^b) (V h) (ξ h)) :
    Strong n f γ χ V := by
  refine hd.trans (Cube.pr_mono fun h hh => ?_)
  have ht : Tracks γ χ (2^n) (V h) (ξ h) := by
    intro y l v hl hx
    obtain ⟨z,hz⟩ := hv h hh y l v hl hx
    exact ⟨z,hz.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hb)
      ((norm_nonneg l).trans (le_max_left _ _)))⟩
  unfold good mass
  refine ((eps_le ha).trans (hm h hh)).trans ?_
  apply le_trans _ (single_le_sum (f := fun u => if Tracks γ χ (2^n) (V h) u then
    freqMass f ![h.1,h.2] u else 0) (fun u _ => ?_) (mem_univ (ξ h)))
  · rw [if_pos ht]
  split
  · exact Glue.mass_nn _ _ _
  exact le_rfl

end Test

theorem measured (hp : Pairs 8) (hr : Refine) : Measured := by
  intro A hA
  obtain ⟨a,ha,H⟩ := Test.select A hA
  obtain ⟨b,hb,Hb⟩ := hp a ha
  obtain ⟨c,hc,Hc⟩ := hr b hb
  obtain ⟨d,hd,Hd⟩ := Test.initial c hc
  obtain ⟨u,hu,Hu⟩ := Test.polish
  let M := d+c+10+a
  have hM : 1 ≤ M := by unfold M; omega
  have hm : M ≤ u*M := Nat.le_mul_of_pos_left _ hu
  refine ⟨u*M,hM.trans hm,?_⟩
  intro t ht
  obtain ⟨B,hB⟩ := Hb t ht
  obtain ⟨C,hC⟩ := Hc t ht
  obtain ⟨D,hD⟩ := Hd t ht
  refine ⟨max (max B C) (max D 3),?_⟩
  intro p _ hlarge f hf h
  obtain ⟨⟨hb',hc'⟩,hd',hp'⟩ := (show (B ≤ p ∧ C ≤ p) ∧ D ≤ p ∧ 3 ≤ p by
    simpa only [max_le_iff] using hlarge)
  have ht' : 2 ≤ t^8 := ht.trans (Nat.le_self_pow (by decide) _)
  obtain ⟨E,ξ,hE,hsep,hξ⟩ := H ht' hf h
  let q := fun x y => ((ξ (x,y)).val:ℝ)/p
  obtain ⟨S,hs,hS,r₀,s₀,d₀,X₀,Y₀,U₀,P₀,Q₀,hX₀,hY₀,hd₀,hrep⟩ :=
    hB hb' E q hE hsep
  obtain ⟨F,hf',hF,r,s,j,e,X,Y,U,W,P,Q,hX,hY,hj,he,href⟩ :=
    hC hc' S q hS (⟨fun x y z t v hy hz ht hv he => hsep.1 x y z t v
      (hs _ hy) (hs _ hz) (hs _ ht) (hs _ hv) he,
      fun y x z t v hx hz ht hv he => hsep.2 y x z t v
        (hs _ hx) (hs _ hz) (hs _ ht) (hs _ hv) he⟩)
      X₀ Y₀ U₀ P₀ Q₀ hX₀ hY₀ hd₀ hrep
  obtain ⟨m,γ,χ,Z,T,V,hZ,hstable,hγ,hclock,hV,htest⟩ :=
    hD hd' F ξ X Y U W P Q hX hY hj he href
  have hle (i) (hi : i ≤ M) : i*t^8 ≤ M*t^8 := Nat.mul_le_mul_right _ hi
  have hdim : m+e ≤ 2^(M*t^8) :=
    (Test.dimension ht hZ.size he).trans (Nat.pow_le_pow_right (by decide)
      (hle _ (by unfold M; omega)))
  have hdM := hle d (by unfold M; omega)
  have hstrong : Test.Strong (M*t^8) f γ χ V :=
    Test.strong_single (hle a (by unfold M; omega)) hdM
      ((eps_le (hle c (by unfold M; omega))).trans hF)
      (fun z hz => hξ z (hs _ (hf' _ hz))) htest
  obtain ⟨s₁,s₂,S',hS'⟩ := Hu hp' (ht'.trans (Nat.le_mul_of_pos_left _ hM)) hdim f γ χ Z T V
    hf (PairProof.lift_up hZ hdM) (PairProof.stable_up hstable hdM) hγ hclock hV hstrong
  rw [← Nat.mul_assoc] at hS'
  refine ⟨m,e,γ,χ,Z,Test.averaged T,s₁,s₂,S',?_,hS'⟩
  exact he.trans (Nat.mul_le_mul_right _ ((show c ≤ M by unfold M; omega).trans hm))

#print axioms Test.strong_single
#print axioms measured
end Cyclic.Orders.NearFour.Exact
end
