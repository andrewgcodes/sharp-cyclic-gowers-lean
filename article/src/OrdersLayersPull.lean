import OrdersLayersProfile
import OrdersLayersLie
import OrdersBracketRecorded
import OrdersControlHaarBase
import OrdersHaarInduction
import OrdersPeel

/-! Pulling a test along a filtered map costs nothing at any level.
Purification preserves the same ideal by moving the projection
to the test. These also give the rank-one base case. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Module
open Sharp (eps Z)
set_option autoImplicit false
variable {d e k n r B C : ℕ} {G : Model d} {H : Model e} {D E : ℕ → ℕ} {δ η : ℝ}

theorem Model.CaptureExact.mono {f : G.Space → ℂ} (h : G.CaptureExact f D B δ)
    (hd : ∀ i, 1 ≤ i → D i ≤ E i) (hb : B ≤ C) (he : η ≤ δ) :
    G.CaptureExact f E C η := by
  obtain ⟨W,hw,hD,hB,A,ha,hi,hp⟩ := h
  exact ⟨W,hw,hD.mono hd,hB.mono hb,A,ha,hi,he.trans hp⟩

theorem Model.Hom.pull_exact (π : G.Hom H) (hc : Continuous π.toFun)
    {g : H.Readout} {f : G.Readout}
    (he : ∀ A : H.Readout, H.pairing g A = G.pairing f (A ∘ π.induced))
    (h : H.CaptureExact g D B δ) : G.CaptureExact f D B δ := by
  obtain ⟨W,hw,hd,hb,A,hA,hi,hp⟩ := h
  refine ⟨_,π.ideal_comap hc hw,hd.pull _ (π.layers_le hc),hb.pull _ (π.logQ_bracket hc),
    A.comp ⟨_,π.continuous_induced hc⟩,fun x => hA _,?_,hp.trans_eq (congrArg norm (he A))⟩
  intro x hx y
  change A (π.induced (G.leftAction x y)) = A (π.induced y)
  rw [π.induced_action]
  exact hi _ ((π.mem_comap_iff hc x).mp hx) _

theorem Model.Strict.pull_exact {π : G.Hom H} (hp : Strict π)
    {g : H.Readout} {f : G.Readout} (he : ∀ x, g (hp.induced x) = f x)
    (h : H.CaptureExact g D B δ) : G.CaptureExact f D B δ := by
  apply π.pull_exact hp.cont _ h
  intro A
  have hf : ⇑f = ⇑g ∘ hp.induced := funext fun x => (he x).symm
  rw [hf]
  exact (hp.pairing_pull g A g.continuous.measurable A.continuous.measurable).symm

theorem Central.capture_exact (A : Central G r) (F : G.Readout) (χ : Z r)
    (h : G.CaptureExact (A.mode F χ) D B δ) : G.CaptureExact F D B δ := by
  obtain ⟨W,hw,hd,hb,T,ht,hi,hp⟩ := h
  exact ⟨W,hw,hd,hb,A.mode T χ,A.mode_bound T ht χ,A.mode_invariant T hi χ,
    hp.trans_eq (congrArg norm (A.mode_pairing F T χ))⟩

theorem HaarAtExact.lower (ih : HaarAtExact (k-1) n D B δ) (hk : 1 ≤ k)
    (G : Model d) (h : G.step = k) (F : G.Readout) (hf : ∀ x, ‖F x‖ ≤ 1)
    (ht : ∀ z, G.level G.step z → ∀ x, F (G.leftAction z x) = F x)
    (hb : eps n ≤ ‖G.meanCube k F‖) : G.CaptureExact F D B δ := by
  have h' : k-1+1 = k := by omega
  obtain ⟨e,J,hs,π,hπ,_,g,he,hc⟩ := G.truncate_readout (k-1) F
    (by rw [h',← h]; exact ht)
  apply hπ.pull_exact he
  refine ih J hs g ?_ ?_
  · intro y
    obtain ⟨x,rfl⟩ := hπ.onto_induced y
    rw [he]
    exact hf _
  · rw [h',← hc]
    exact hb

theorem HaarAtExact.face_lower (ih : HaarAtExact (k-1) n D B δ) (hk : 1 ≤ k)
    (hp : 0 < δ) : FaceLower k n B := by
  intro d G hs f hf h
  obtain ⟨W,hW,_,hc,A,_,hi,hp'⟩ := ih G hs f hf (by rwa [show k-1+1 = k by omega])
  exact ⟨W,hW,hc,A,hi,norm_pos_iff.mp (hp.trans_le hp')⟩

theorem haar_one_exact : HaarBoundExact 1 := by
  refine ⟨3,by decide,?_⟩
  intro n hn d G hs F hf h
  obtain ⟨W,hW,hd,ht⟩ := haar_one_at hn G hs F hf h
  have hz (x y : VecQ d) : G.bracketQ x y ∈ W := by
    have hx : x ∈ G.layerQ 1 := by simp
    have hy : y ∈ G.layerQ 1 := by simp
    have he := G.bracketQ_layer hx hy
    rw [show 1+1 = G.step+1 by omega,G.layerQ_end] at he
    exact (show (⊥ : Submodule ℚ (VecQ d)) ≤ W from bot_le) he
  refine ⟨W,hW,?_,(G.jointCost_abelian hz).mono (hd.trans (by simp)),ht⟩
  intro i hi
  exact (Submodule.finrank_le _).trans (hd.trans (by simp [Nat.sub_eq_zero_of_le hi]))

namespace Layers

abbrev Compressed (G : Model d) (F : G.Readout) (k n C : ℕ) :=
  G.CaptureExact F (fun i => C*n^(k-i)) (C*n^(k-1)) (eps (C*n))

theorem Compressed.mono {F : G.Readout} (h : Compressed G F k n B)
    (hb : B ≤ C) : Compressed G F k n C :=
  Model.CaptureExact.mono h (fun _ _ => Nat.mul_le_mul_right _ hb)
    (Nat.mul_le_mul_right _ hb) (eps_le (Nat.mul_le_mul_right _ hb))

end Layers

#print axioms Model.Hom.pull_exact
#print axioms HaarAtExact.lower
#print axioms haar_one_exact
end Cyclic.Orders.Nil
end
