import OrdersMalcevTransfer
import OrdersAll

/-! Comparison of external competitors with the ordered models.
The same bounds hold for group segments and for cube morphisms
into the quotient. No loss of dimension occurs in either direction. -/
noncomputable section
namespace Cyclic.Orders.Nil.Malcev
open scoped NNReal BigOperators ComplexConjugate commutatorElement
set_option autoImplicit false
variable {d k M N : ℕ} [NeZero N] {L : ℝ≥0}

def External (d k M : ℕ) (L : ℝ≥0) (v : ZMod N → ℂ) : Prop :=
  ∃ (H : Type) (_ : Group H) (P : Frame d H), P.step ≤ k ∧ P.Height M ∧
    ∃ F : H ⧸ P.lattice → ℂ, (∀ x, ‖F x‖ ≤ 1) ∧ P.PullLip L F ∧
      ((∃ g : ℤ → H, P.Segment g ∧ ∀ x : ZMod N, F (QuotientGroup.mk (g x.val)) = v x) ∨
       (∃ g : ZMod N → H ⧸ P.lattice, Morphism P.layer P.lattice g ∧ ∀ x, F (g x) = v x))

theorem External.transport {v : ZMod N → ℂ} (hv : External d k M L v) :
    ∃ u, Test d k M L u ∧ ∀ x : ZMod N, u x.val = v x := by
  obtain ⟨H,inst,P,hk,hm,F,hb,hl,hg⟩ := hv
  rcases hg with ⟨g,hg,he⟩ | ⟨g,hg,he⟩
  · exact ⟨_,P.transport_segment hk hb hl hm hg,he⟩
  · refine ⟨_,P.transport_periodic hk hb hl hm hg,fun x => ?_⟩
    rw [Int.cast_natCast,ZMod.natCast_zmod_val,he]

def standard (G : Model d) : Frame d G.Point where
  step := G.step
  w := G.w
  positive := G.positive
  degree := G.degree
  sorted := G.sorted
  layer := G.filtration
  decreasing := fun _ _ h _ hx => G.level_mono h hx
  comm := fun hx hy => (Subgroup.commutator_le.mp (G.filtration_comm _ _)) _ hx _ hy
  axis := G.generator
  chart := G.ofVec
  ordered := G.factors_prod
  adapted := fun _ _ => Iff.rfl
  lattice := G.lattice
  integer := fun _ => Iff.rfl
  continuous := G.smooth_mul.continuous

lemma standard_height (G : Model d) (h : G.Rationality M ∨ G.PresentationHeight M) :
    (standard G).Height M := by
  rcases h with h|h
  · left
    intro i j k
    have he (s t : ℝ) : G.ofVec.symm ⁅G.generator i (Multiplicative.ofAdd s),
        G.generator j (Multiplicative.ofAdd t)⁆ = G.comm (axis i s) (axis j t) :=
      congrArg G.ofVec.symm (G.comm_eq (axis i s) (axis j t)).symm
    change Model.RatHeight M (deriv (fun s : ℝ => deriv (fun t : ℝ =>
        G.ofVec.symm ⁅G.generator i (Multiplicative.ofAdd s),G.generator j (Multiplicative.ofAdd t)⁆ k)
        0) 0)
    simp only [he]
    exact h i j k
  · right; left
    intro i j k
    obtain ⟨n,hn,hb⟩ := (G.presentation_iff M).mp h i j k
    exact (congrArg (abs ·) hn).le.trans hb

lemma standard_cube {a : ℕ} {G : Model d} {c : Vertex a → Vec d} (hc : G.Cube c) :
    Cube (standard G).layer (fun u => G.ofVec (c u)) := by
  induction hc with
  | @basic s t hst x hx =>
    convert Cube.face (V := (standard G).layer) (x := G.ofVec x) s t hst hx using 1
    funext u
    unfold Model.face
    split <;> rfl
  | mul _ _ ih ik => exact ih.mul ik
  | inv _ ih => exact ih.inv

omit [NeZero N] in
theorem Test.external {u : ℤ → ℂ} (h : Test d k M L u) :
    External d k M L (fun x : ZMod N => u x.val) := by
  obtain ⟨G,hs,hG,g,hg,F,hb,hl,he⟩ := h
  refine ⟨G.Point,_,standard G,hs,standard_height G hG,F,hb,?_,
    .inl ⟨fun n => G.ofVec (g n),.inr (fun _ x h => standard_cube (hg.cube x h)),fun x => he x.val⟩⟩
  rcases hl with hl|hl
  · left
    intro x y
    rw [← dist_eq_norm_sub]
    exact (hl.dist_le_mul _ _).trans_eq (congrArg ((L:ℝ)*·) (G.chain_formula x y).symm)
  · right
    let _ := G.wordMetric
    intro x y
    rw [← dist_eq_norm_sub]
    exact (hl.dist_le_mul _ _).trans_eq (congrArg ((L:ℝ)*·) (G.qword_formula x y))

#print axioms External.transport
#print axioms Test.external
end Cyclic.Orders.Nil.Malcev
end
