import OrdersUnitsLift
import OrdersUnitsClock
import OrdersApexEmbed

/-! The common clock is translated inside the suspension before it is
copied to every factor. The target group is fixed before the readout,
and its dimension is linear in the number of bounded blocks. -/
noncomputable section
namespace Cyclic.Orders.Nil.Units
open Transfer Gowers Interleaved
open scoped ComplexConjugate
set_option autoImplicit false

theorem linearize {d s D : ℕ} {G : Model d} (hs : 2 ≤ s) (hstep : G.step = s-1)
    (hb : Blocks G D) :
    ∃ e ≤ dimension s (s^2) * D, ∃ K : Model e, K.step = s-1 ∧ K.Rationality 1 ∧
      K.PresentationHeight 1 ∧ ∀ L : ℝ, 0 ≤ L → ∃ B : ℝ, 0 ≤ B ∧
      ∀ F, G.Decoder 1 L F → ∀ {N p : ℕ} [NeZero N] [NeZero p] {w : ℤ → Vec d},
      G.Curve w → ∀ (t : ZMod N) (m : Fin (copies N p)), ∃ g A,
        K.Linear N g ∧ K.Decoder 1 B A ∧
          ∀ x : ZMod N, A (K.orbit g x) = pullTest t m.val (fun y : ZMod p => F (w y.val)) x := by
  obtain ⟨n,d',J,hn,hD,hJ,⟨P⟩⟩ := hb
  let : NeZero n := ⟨by omega⟩
  obtain ⟨Q⟩ := P.cover
  have hj (i : Fin n) :
      (Clock.parts J i).step = s-1 ∧ Period.dim (J i) ≤ 1+(s-1)*(s^2) := by
    obtain ⟨he,hd⟩ := hJ i
    rw [hstep, Nat.sub_add_cancel (by omega : 1 ≤ s)] at hd
    have h := Period.dim_bound (J i)
    rw [he,hstep] at h
    refine ⟨?_,h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hd) _)⟩
    rw [Clock.parts,Period.step_eq,he,hstep]
    omega
  obtain ⟨e,K,hk,he,hr,hp,π,hπ⟩ := product_embed hs (Clock.parts J) hj
  refine ⟨e,he.trans (Nat.mul_le_mul_left _ hD),K,hk,hr,hp,fun L hL => ?_⟩
  obtain ⟨L₁,h₁,H₁⟩ := Q.extend L hL
  obtain ⟨L₂,h₂,H₂⟩ := Period.pull_block (model J) L₁ h₁
  obtain ⟨L₃,h₃,H₃⟩ := Clock.extend J L₂ (zero_le_one.trans h₂)
  obtain ⟨B,hB,H₄⟩ := hπ L₃ h₃
  refine ⟨B,hB,fun F hF => ?_⟩
  obtain ⟨F₁,hF₁,e₁⟩ := H₁ F hF
  intro N p _ _ w hw t m
  obtain ⟨g,F₂,hg,hF₂,e₂⟩ := H₂ (Q.lift_curve hw) hF₁ t m
  obtain ⟨F₃,hF₃,e₃⟩ := H₃ F₂ hF₂
  obtain ⟨A,hA,e₄⟩ := H₄ F₃ hF₃
  refine ⟨_,A,π.linear ((Clock.embed J).linear hg),hA,fun x => ?_⟩
  rw [Model.orbit,← π.pow,e₄,← (Clock.embed J).pow,e₃]
  change F₂ ((Period.H (model J)).orbit g x) = _
  rw [e₂]
  have hh (y : ZMod p) : F₁ (Q.sectionMap (w y.val)) = F (w y.val) := by
    rw [e₁ _ (Q.section_mem _),Q.section_map]
  simp only [hh]

theorem pull {T : Source} {s D : ℕ} (hs : 2 ≤ s) (hstep : T.G.step = s-1)
    (hb : Blocks T.G D) (hf : ∃ L : ℝ, 0 ≤ L ∧ T.G.Decoder 1 L T.F) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {N p : ℕ} [NeZero N] [NeZero p] {u : ZMod p → Vec T.d},
      T.G.Polynomial u → ∀ (t : ZMod N) (m : Fin (copies N p)),
        Periodic s (dimension s (s^2) * D) B (pullTest t m.val (fun y => conj (T.F (u y)))) := by
  obtain ⟨e,he,K,hk,hr,hp,H⟩ := linearize hs hstep hb
  obtain ⟨L,hL,hF⟩ := hf
  obtain ⟨B,hB,H'⟩ := H L hL
  refine ⟨B,hB,?_⟩
  intro N p _ _ u hu t m
  obtain ⟨w,hw,hwe⟩ := hu.lift_zmod
  obtain ⟨g,A,hg,hA,ha⟩ := H' T.F hF hw t m
  refine ⟨e,he,K,hk,hr,hp,g,hg,A,hA,fun x => ?_⟩
  rw [ha]
  have hh (y : ZMod p) : T.F (w y.val) = T.F (u y) := by
    simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using hF.eq (hwe y.val)
  simp only [pullTest,atBlock,hh,map_mul,Complex.conj_ofReal]

#print axioms linearize
#print axioms pull
end Cyclic.Orders.Nil.Units
end
