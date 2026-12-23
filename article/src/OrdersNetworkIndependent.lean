import OrdersNetworkHaar

/-! Joint Haar marginals. If a real cube can displace one prescribed
vertex while fixing all the other prescribed vertices, its marginal
remains Haar after restricting events at those other vertices. -/

noncomputable section
namespace Cyclic.Orders.Nil.Model
open MeasureTheory Sampling
open scoped Classical
set_option autoImplicit false
variable {d : ℕ} (G : Model d)
open Finset
open scoped ENNReal
variable {a : ℕ} {ι : Type}

theorem invariant_finite (μ : Measure G.Space) [IsFiniteMeasure μ]
    (h : ∀ u, MeasurePreserving (G.leftAction u) μ μ) : μ = μ Set.univ • G.haar := by
  by_cases hz : μ Set.univ = 0
  · rw [hz,zero_smul]
    exact Measure.measure_univ_eq_zero.mp hz
  let ν := (μ Set.univ)⁻¹ • μ
  let _ : IsProbabilityMeasure ν := ⟨by
    rw [show ν = _ from rfl,Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel hz
      (measure_ne_top _ _)]⟩
  have he := G.haar_unique ν (fun u => (h u).smul_measure _)
  rw [← he,show ν = _ from rfl,smul_smul,ENNReal.mul_inv_cancel hz (measure_ne_top _ _),one_smul]

theorem marginal_restrict (v : Vertex a) {E : Set (Vertex a → G.Space)}
    (hE : MeasurableSet E)
    (h : ∀ u : Vec d, ∃ c : Vertex a → Vec d, G.Cube c ∧ c v = u ∧
      (fun (q : Vertex a → G.Space) w => G.leftAction (c w) (q w)) ⁻¹' E = E) :
    ((G.haarCubes a).restrict E).map (fun q => q v) =
      G.haarCubes a E • G.haar := by
  let f := fun q : Vertex a → G.Space => q v
  have hf : Measurable f := measurable_pi_apply _
  let ν := (G.haarCubes a).restrict E
  have hu : (ν.map f) Set.univ = G.haarCubes a E := by
    rw [Measure.map_apply hf MeasurableSet.univ,Set.preimage_univ,Measure.restrict_apply_univ]
  rw [← hu]
  apply G.invariant_finite
  intro u
  obtain ⟨c,hc,hv,he⟩ := h u
  let T := fun (q : Vertex a → G.Space) w => G.leftAction (c w) (q w)
  have ht : MeasurePreserving T ν ν := by
    have ht := (G.haarCubes_invariant a hc).restrict_preimage hE
    rw [he] at ht
    exact ht
  have hm := (G.continuous_leftAction u).measurable
  have ha : G.leftAction u ∘ f = f ∘ T := by funext q; rw [← hv]; rfl
  refine ⟨hm,?_⟩
  change Measure.map (G.leftAction u) (ν.map f) = ν.map f
  rw [Measure.map_map hm hf,ha,← Measure.map_map hf ht.measurable,ht.map_eq]

def Separates (p : ι → Vertex a) : Prop :=
  ∀ i (u : Vec d), ∃ c : Vertex a → Vec d, G.Cube c ∧ c (p i) = u ∧ ∀ j, j ≠ i → c (p j) = 0

@[simp] lemma leftAction_zero (x : G.Space) : G.leftAction 0 x = x := one_smul G.Point x

theorem independent_rectangle {p : ι → Vertex a} (h : G.Separates p)
    (S : ι → Set G.Space) (hS : ∀ i, MeasurableSet (S i)) (s : Finset ι) :
    G.haarCubes a {q | ∀ j ∈ s, q (p j) ∈ S j} = ∏ j ∈ s, G.haar (S j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let E := {q : Vertex a → G.Space | ∀ j ∈ s, q (p j) ∈ S j}
    have he : MeasurableSet E := by
      simp only [E,Set.ofPred_forall]
      exact s.measurableSet_biInter (fun j _ => measurable_pi_apply (p j) (hS j))
    have hr := G.marginal_restrict (p i) he (by
      intro u
      obtain ⟨c,hc,hu,hz⟩ := h i u
      refine ⟨c,hc,hu,?_⟩
      ext q
      change (∀ j ∈ s, G.leftAction (c (p j)) (q (p j)) ∈ S j) ↔ _
      exact forall_congr' fun j => forall_congr' fun hj => by
        rw [hz j (ne_of_mem_of_not_mem hj hi),leftAction_zero])
    have hm : Measurable (fun q : Vertex a → G.Space => q (p i)) := measurable_pi_apply _
    have ht := congrArg (fun ν : Measure G.Space => ν (S i)) hr
    rw [Measure.map_apply hm (hS i),Measure.restrict_apply (hm (hS i)),Measure.smul_apply,
      smul_eq_mul] at ht
    have heq : {q : Vertex a → G.Space | ∀ j ∈ insert i s, q (p j) ∈ S j} =
        (fun q => q (p i)) ⁻¹' S i ∩ E := by ext; simp [E]
    rw [heq,ht,prod_insert hi,mul_comm]
    exact congrArg (G.haar (S i) * ·) ih

theorem independent [Fintype ι] {p : ι → Vertex a} (h : G.Separates p) :
    MeasurePreserving (fun (q : Vertex a → G.Space) i => q (p i))
      (G.haarCubes a) (Measure.pi (fun _ : ι => G.haar)) := by
  have hm : Measurable (fun (q : Vertex a → G.Space) i => q (p i)) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply _
  refine ⟨hm,(Measure.pi_eq ?_).symm⟩
  intro S hS
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hS)]
  simpa only [Set.preimage,Set.mem_pi,Set.mem_univ,Finset.mem_univ,forall_true_left] using
    G.independent_rectangle h S hS univ

#print axioms invariant_finite
#print axioms marginal_restrict
#print axioms independent
end Cyclic.Orders.Nil.Model
end
