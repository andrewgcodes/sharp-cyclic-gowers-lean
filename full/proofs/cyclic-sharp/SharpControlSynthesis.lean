import SharpControlBandProjection

/-!
# Finite vertical synthesis and descent to the original lattice

The active labels are unchanged by lattice shifts. The true frequencies
are translated by M n, cancelling the change of phase in the section.
-/
noncomputable section
namespace Cyclic.Sharp.Vertical.Packet
open Coord MeasureTheory Finset Filter
open scoped Classical Matrix ComplexConjugate
set_option autoImplicit false
variable {d N s : ℕ} {G : Model d} {χ : Z (count G 3)} {f : Regular.Readout G}
  {U : Split (M G χ)} (p : Packet G f χ U N) (i : Primitive (count G 1) s)
  (S : Finset (MidFreq G))

def summand (g : Vec d) (l : MidFreq G) : ℂ :=
  SparseChart.terms G χ U (p.trunc i S) g l

def sumCover (g : Vec d) : ℂ :=
  ∑ l ∈ indices G χ U (part G 1 g) S, p.summand i S g l

lemma sumCover_labels (g : Vec d) :
    p.sumCover i S g =
      ∑ l ∈ S, p.summand i S g (labels G χ U (part G 1 g) l) := by
  rw [sumCover,indices,Finset.sum_map]
  rfl

lemma sumCover_tsum (g : Vec d) : p.sumCover i S g = ∑' l, p.summand i S g l := by
  symm
  refine tsum_eq_sum (s := indices G χ U (part G 1 g) S) fun l hl => ?_
  rw [summand,SparseChart.terms,p.trunc_off i S _ hl,zero_mul]

lemma sumCover_norm (hf : ∀ x, ‖f x‖ ≤ 1) (g : Vec d) : ‖p.sumCover i S g‖ ≤ S.card := by
  rw [sumCover_labels]
  apply (norm_sum_le _ _).trans
  apply (sum_le_card_nsmul S _ 1 ?_).trans
  · simp
  intro l _
  rw [summand,SparseChart.terms,norm_mul,Twist.phase_norm,mul_one]
  exact p.trunc_bound i S hf _

lemma sumCover_meas : Measurable (p.sumCover i S) := by
  simp only [funext (p.sumCover_labels i S)]
  apply Finset.measurable_fun_sum
  intro l _
  let a := part G 1
  let k := fun g => labels G χ U (a g) l
  have ha : Measurable a := a.continuous_of_finiteDimensional.measurable
  have hk : Measurable k := (labels_meas U l).comp ha
  have hc : Measurable (fun g => pairing (k g) (part G 2 g)) := by
    have hm : Measurable (fun z : Middle G × MidFreq G => pairing z.2 z.1) :=
      measurable_from_prod_countable_left (fun j => (pairing j).continuous_of_finiteDimensional.measurable)
    have hp : Measurable (fun g => (part G 2 g,k g)) :=
      (part G 2).continuous_of_finiteDimensional.measurable.prodMk hk
    exact hm.comp (f := fun g => (part G 2 g,k g)) hp
  have ht := ((pairing χ).comp (part G 3)).continuous_of_finiteDimensional.measurable
  have hΓ := (Γ_measurable G χ U).comp (ha.prodMk hk)
  have he : Continuous Gowers.e := by unfold Gowers.e; fun_prop
  have h1 : Measurable (fun g => p.trunc i S (a g,k g)) :=
    (p.trunc_meas i S).comp (f := fun g => (a g,k g)) (ha.prodMk hk)
  have h2 : Measurable (fun g => SparseChart.phase G χ U (k g) g) :=
    (hc.add ht).sub hΓ
  exact h1.mul (he.measurable.comp (f := fun g => SparseChart.phase G χ U (k g) g) h2)

lemma phase_lattice (U : Split (M G χ)) (g b : Vec d) (n : Period G)
    (hn : part G 1 b = realZ n) (hb : integral b) (l : MidFreq G) :
    Gowers.e (gaugePhase G χ U n (part G 1 g,l)) *
      Gowers.e (SparseChart.phase G χ U (l + M G χ *ᵥ n) (G.mul g b)) =
      Gowers.e (SparseChart.phase G χ U l g) := by
  let l' := l + M G χ *ᵥ n
  obtain ⟨r,hr⟩ := pairing_whole l' (integral_part G 2 hb)
  obtain ⟨s,hs⟩ := pairing_whole χ (integral_part G 3 hb)
  have he : gaugePhase G χ U n (part G 1 g,l) + SparseChart.phase G χ U l' (G.mul g b) =
      SparseChart.phase G χ U l g + ((r+s:ℤ):ℝ) := by
    have hu := pairing_add l (M G χ *ᵥ n) (part G 2 g)
    rw [M_pair] at hu
    change pairing l' _ = _ at hu
    rw [gaugePhase_eq]
    change increment G χ U (realZ n) l l' (part G 1 g) + _ = _
    simp only [increment,SparseChart.phase,SparseChart.second_mul,SparseChart.third_mul,
      first_mul,hn,map_sub,map_add,H,Int.cast_add]
    linarith only [hu,hr,hs]
  rw [← Twist.phase_add,he,Twist.phase_add,Twist.phase_int,mul_one]

variable {p i}
namespace Flat
variable (h : p.Flat i)
include h

lemma summand_lattice (g b : Vec d) (n : Period G) (hn : part G 1 b = realZ n)
    (hb : integral b) (l : MidFreq G) :
    p.summand i S (G.mul g b) (l + M G χ *ᵥ n) = p.summand i S g l := by
  rw [summand,summand,SparseChart.terms,SparseChart.terms,first_mul,hn]
  have h' := h.trunc_shift S (part G 1 g,l) n
  simp only [shiftVector,Prod.mk_add_mk] at h'
  rw [h',mul_comm (Gowers.e _),mul_assoc,phase_lattice U g b n hn hb l]

lemma sumCover_invariant : G.Invariant (p.sumCover i S) := by
  intro g b hb
  obtain ⟨n,hn⟩ : ∃ n, part G 1 b = realZ n := by
    choose n hn using integral_part G 1 hb
    exact ⟨n,funext hn⟩
  rw [sumCover_labels,sumCover_labels,first_mul,hn]
  exact sum_congr rfl fun l _ => by rw [labels_shift,h.summand_lattice S g b n hn hb]

lemma sumCover_fixed (g k : Vec d) (hk : p.kernelAt i.K k) :
    p.sumCover i S (G.mul g k) = p.sumCover i S g := by
  have hh : SparseChart.Retained G p.span p.origin (realSpace i.K) (p.trunc i S) := by
    constructor
    · intro a l he
      exact p.kept_coset (x := (a,l)) (by by_contra hh;exact he (h.trunc_zero S hh))
    intro a l t ht
    simpa only [Prod.mk_add_mk,add_zero] using h.trunc_fixed S (a,l) ht
  rw [sumCover_tsum,sumCover_tsum]
  exact congrArg tsum (SparseChart.terms_fixed G χ U h.radical h.obstruction_vanish hh hk g)

end Flat

variable (h : p.Flat i)

def Flat.write (h : p.Flat i) : G.Space → ℂ :=
  Quotient.lift (fun x : G.Point => p.sumCover i S x)
    (fun _ _ he => (h.sumCover_invariant S).eq (QuotientGroup.leftRel_apply.mp he))

lemma Flat.write_project (g : Vec d) : h.write S (G.project g) = p.sumCover i S g := rfl

lemma Flat.write_meas : Measurable (h.write S) := by
  intro t ht
  change MeasurableSet[borel G.Space] (h.write S ⁻¹' t)
  rw [← G.project_continuous.map_eq_borel G.project_surjective]
  exact p.sumCover_meas i S ht

lemma Flat.write_norm (hf : ∀ x, ‖f x‖ ≤ 1) (x : G.Space) : ‖h.write S x‖ ≤ S.card := by
  obtain ⟨g,rfl⟩ := G.project_surjective x
  exact p.sumCover_norm i S hf g

lemma Flat.write_fixed : Transfer.constantAlong G (p.kernelAt i.K) (h.write S) := by
  exact fun g k hk => h.sumCover_fixed S g k hk

#print axioms sumCover_meas
#print axioms phase_lattice
#print axioms Flat.sumCover_invariant
#print axioms Flat.write_fixed
#print axioms Flat.write_meas
end Cyclic.Sharp.Vertical.Packet
