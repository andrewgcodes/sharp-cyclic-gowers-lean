import OrdersPartnersConditionalDefs

noncomputable section
namespace Cyclic.Orders.Nil
open MeasureTheory Filter Topology
open scoped Classical BigOperators ComplexConjugate ENNReal
set_option autoImplicit false

variable {d : ℕ} {G : Model d} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
variable {μ : Measure X} {π : X → G.Space} {F : X → ℂ} {B B' : G.Readout}

namespace Model

lemma action_mul (G : Model d) (a b : Vec d) (y : G.Space) :
    G.leftAction (G.mul a b) y = G.leftAction a (G.leftAction b y) :=
  mul_smul (G.ofVec a) (G.ofVec b) y

lemma action_inv_left (G : Model d) (a : Vec d) (y : G.Space) :
    G.leftAction (G.inv a) (G.leftAction a y) = y := by
  rw [← G.action_mul,G.inv_mul]
  exact one_smul G.Point y

lemma action_inv_right (G : Model d) (a : Vec d) (y : G.Space) :
    G.leftAction a (G.leftAction (G.inv a) y) = y := by
  rw [← G.action_mul,G.mul_inv]
  exact one_smul G.Point y

lemma open_haar (G : Model d) : G.haar.IsOpenPosMeasure := by
  constructor
  intro S hs hne hz
  have ha (v : Vec d) : ∀ᵐ y ∂G.haar, G.leftAction v y ∉ S := by
    apply (G.haar_invariant v).quasiMeasurePreserving.ae (p := fun y => y ∉ S)
    simpa [ae_iff] using hz
  have ht : ∀ᵐ y ∂G.haar, ∀ᵐ v : Vec d, G.leftAction v y ∉ S := by
    have hm : MeasurableSet {p : Vec d × G.Space | G.leftAction p.1 p.2 ∉ S} :=
      G.continuous_action.measurable hs.measurableSet.compl
    exact (Measure.ae_ae_comm (p := fun v y => G.leftAction v y ∉ S) hm).mp (ae_of_all _ ha)
  obtain ⟨y,hy⟩ := ht.exists
  obtain ⟨p,rfl⟩ := G.project_surjective y
  obtain ⟨z,hz'⟩ := hne
  obtain ⟨q,rfl⟩ := G.project_surjective z
  have hc : Continuous (fun v => G.leftAction v (G.project p)) :=
    G.continuous_action.comp (continuous_id.prodMk continuous_const)
  have hd : Dense {v | G.leftAction v (G.project p) ∉ S} := Measure.dense_of_ae hy
  have hle := closure_minimal (Set.Subset.refl _) (hs.isClosed_compl.preimage hc)
  have hbad := hle (hd (G.mul q (G.inv p)))
  exact hbad (by simpa using hz')

end Model

namespace Smooth

variable {b : G.Space → ℂ} {ω : Vec d → ℝ}

/-- One conull set of points works simultaneously for all sufficiently
small displacements. Intersect the two translated full measure sets
of group parameters before passing to the identity. -/
lemma between (hw : Continuous ω) (hz : ω 0 = 0)
    (y : G.Space) (v : Vec d)
    (hy : ∀ᵐ a : Vec d, dist (b (G.leftAction a y)) (b y) ≤ ω a)
    (hv : ∀ᵐ a : Vec d,
      dist (b (G.leftAction a (G.leftAction v y))) (b (G.leftAction v y)) ≤ ω a) :
    dist (b (G.leftAction v y)) (b y) ≤ ω v := by
  have h := (G.volume_right v).quasiMeasurePreserving.ae hy
  have hd : ∀ᵐ a : Vec d, dist (b (G.leftAction v y)) (b y) ≤ ω a + ω (G.mul a v) := by
    filter_upwards [h,hv] with a ha hb
    rw [Model.action_mul] at ha
    exact (dist_triangle_left _ _ _).trans (add_le_add hb ha)
  have hc := isClosed_le (continuous_const (y := dist (b (G.leftAction v y)) (b y)))
    (hw.add (hw.comp (G.continuous_mul.comp (continuous_id.prodMk (continuous_const (y:=v))))))
  have hi := closure_minimal (Set.Subset.refl _) hc ((Measure.dense_of_ae hd) 0)
  change dist (b (G.leftAction v y)) (b y) ≤ ω 0 + ω (G.mul 0 v) at hi
  rwa [hz,zero_add,G.zero_mul] at hi

lemma recover (hb : Measurable b) (hu : ∀ y, ‖b y‖ ≤ 1)
    (hw : Continuous ω) (hz : ω 0 = 0)
    (h : ∀ v, ∀ᵐ y ∂G.haar, dist (b (G.leftAction v y)) (b y) ≤ ω v) :
    ∃ B : G.Readout, (∀ y, ‖B y‖ ≤ 1) ∧ b =ᵐ[G.haar] B := by
  let _ := G.open_haar
  let S := {y : G.Space | ∀ᵐ v : Vec d, dist (b (G.leftAction v y)) (b y) ≤ ω v}
  have hs : ∀ᵐ y ∂G.haar, y ∈ S := by
    have hm : MeasurableSet {p : Vec d × G.Space |
        dist (b (G.leftAction p.1 p.2)) (b p.2) ≤ ω p.1} :=
      measurableSet_le ((hb.comp G.continuous_action.measurable).dist (hb.comp measurable_snd))
        (hw.measurable.comp measurable_fst)
    exact (Measure.ae_ae_comm (p := fun v y => dist (b (G.leftAction v y)) (b y) ≤ ω v) hm).mp
      (ae_of_all _ h)
  have hd : Dense S := Measure.dense_of_ae hs
  have hc : UniformContinuous (fun y : S => b y.val) := by
    refine Metric.uniformContinuous_iff.mpr ?_
    intro ε hε
    obtain ⟨δ,hδ,hsmall⟩ := Metric.continuousAt_iff.mp (hw.continuousAt (x := 0)) ε hε
    obtain ⟨C,hC⟩ := G.stepBound_exists
    refine ⟨min δ 1 / C,div_pos (lt_min hδ zero_lt_one) hC.pos,?_⟩
    rintro ⟨x,hx⟩ ⟨y,hy⟩ hxy
    change dist x y < _ at hxy
    obtain ⟨u,rfl⟩ := G.project_surjective x
    obtain ⟨v,rfl⟩ := G.project_surjective y
    rw [G.dist_project,lt_div_iff₀ hC.pos,mul_comm,lt_min_iff] at hxy
    obtain ⟨a,ha,hb'⟩ := hC.displacement hxy.2
    have he : G.leftAction a (G.project u) = G.project v := G.project_eq.mpr ha
    have hl := hsmall (show dist a 0 < δ by rw [dist_zero_right]; exact hb'.trans_lt hxy.1)
    rw [hz,dist_zero_right,Real.norm_eq_abs] at hl
    have ht := between (b := b) hw hz (G.project u) a hx (he.symm ▸ hy)
    rw [he,dist_comm] at ht
    exact ht.trans_lt ((le_abs_self _).trans_lt hl)
  let B : G.Readout := ⟨hd.extend (fun y : S => b y.val),(hd.uniformContinuous_extend hc).continuous⟩
  have he (y : G.Space) (hy : y ∈ S) : B y = b y := hd.extend_of_ind hc ⟨y,hy⟩
  refine ⟨B,?_,hs.mono fun y hy => (he y hy).symm⟩
  exact fun y => closure_minimal (fun z hz => show ‖B z‖ ≤ 1 by rw [he z hz]; exact hu _)
    (isClosed_le B.continuous.norm continuous_const) (hd y)

#print axioms recover
end Smooth

end Cyclic.Orders.Nil
end
