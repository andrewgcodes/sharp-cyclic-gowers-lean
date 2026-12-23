import OrdersOrderedNearFourRepresentatives
noncomputable section
namespace Cyclic.Orders.NearFour
open Sharp (eps)
open Finset
open Cube (len pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n a c r s d : ℕ} {V G : Type}

namespace Torsion
open U3.Predict
open scoped Pointwise
variable {F K W : Type} [AddCommGroup F] [IsAddTorsionFree F] [AddCommGroup K]
  [AddCommGroup W] [IsAddTorsionFree W] [AddCommGroup G] [AddCommGroup V]

theorem pull_model (π : V →+ G) (hs : Function.Surjective π)
    (q : ZMod p → G) (a : ZMod p → F) (b : ZMod p → K) (M : F × K →+ G)
    (hM : ∀ i, M (a i,b i) = q i)
    (hc : ∀ i j k l, q i + q j = q k + q l → (a i+a j = a k+a l ∧ b i+b j = b k+b l))
    (S : Finset (ZMod p)) (o : ZMod p) (D : ℕ)
    (Y : ZMod p × K → W)
    (hy : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S,
      (x,b x) + (y,b y) = (z,b z) + (w,b w) →
        Y (x,b x) + Y (y,b y) = Y (z,b z) + Y (w,b w))
    (ht : ∀ c : ↥S → ℤ, (∑ i, c i • Y (i.val,b i.val)) = 0 →
      D • (∑ i, c i • ((i.val,b i.val)-(o,b o))) = 0) :
    ∃ f : ZMod p → V, (∀ x ∈ S, π (f x) = D • (q x-q o)) ∧
      len (graph S f + graph S f) ≤ len (graph S q + graph S q) := by
  let u : ↥S → F × W := fun i => (a i.val-a o,Y (i.val,b i.val))
  let g : ↥S → G := fun i => D • (q i.val-q o)
  have h (c : ↥S → ℤ) (he : ∑ i, c i • u i = 0) : ∑ i, c i • g i = 0 := by
    have h₁ : ∑ i, c i • (a i.val - a o) = 0 := by
      simpa only [u,Prod.fst_sum,Prod.smul_fst,Prod.fst_zero] using congrArg Prod.fst he
    have h₂ := ht c (by
      simpa only [u,Prod.snd_sum,Prod.smul_snd,Prod.snd_zero] using congrArg Prod.snd he)
    have hv : D • (∑ i, c i • ((a i.val,b i.val) - (a o,b o))) = 0 := by
      apply Prod.ext
      · simp only [Prod.smul_fst,Prod.fst_sum,Prod.fst_sub,Prod.fst_zero,h₁,smul_zero]
      · simpa only [Prod.smul_snd,Prod.snd_sum,Prod.snd_sub,Prod.snd_zero]
          using congrArg Prod.snd h₂
    have hh := congrArg M hv
    simp only [map_nsmul,map_sum,map_zsmul,map_sub,hM,map_zero] at hh
    simpa only [g,smul_sum,smul_comm D] using hh
  obtain ⟨f,hf,hr⟩ := choose_reps π hs g u h
  let f' := fun x => if hx : x ∈ S then f ⟨x,hx⟩ else 0
  refine ⟨f',fun x hx => by simp only [f',dif_pos hx]; exact hf _,?_⟩
  apply U3.Lifts.sum_images
  intro x hx y hY z hz w hw he
  have h₁ : x + y = z + w := congrArg Prod.fst he
  have h₂ : q x + q y = q z + q w := congrArg Prod.snd he
  obtain ⟨ha,hb⟩ := hc _ _ _ _ h₂
  apply Prod.ext
  · exact h₁
  · change f' x + f' y = f' z + f' w
    simp only [f',dif_pos hx,dif_pos hY,dif_pos hz,dif_pos hw]
    apply hr
    exact Prod.ext (by simp only [u,Prod.fst_add,sub_add_sub_comm,ha])
      (hy _ hx _ hY _ hz _ hw (Prod.ext h₁ hb))

end Torsion
end Cyclic.Orders.NearFour
end
