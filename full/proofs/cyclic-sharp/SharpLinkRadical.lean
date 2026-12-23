import SharpLinkRealization
import SharpDenomPrimitiveSkewDefs
import SharpPartnersE2Defs
import SharpGowersRadical

/-! Restricting a section to passive directions. An affine change in
the lattice phase cancels exactly in the second derivative. -/
noncomputable section
namespace Cyclic.Sharp.Vertical.Packet
open MeasureTheory Coord Gowers
open Lifted.E2 (v β)
open scoped Classical ComplexConjugate
set_option autoImplicit false
variable {d N s : ℕ} {G : Model d} {f : Regular.Readout G} {χ : Z (count G 3)}
  {U : Split (M G χ)} (p : Packet G f χ U N) (i : Primitive (count G 1) s)

structure Good : Prop where
  passive : i.K ≤ (Mrat G χ).ker
  middle : ∀ z ∈ i.K, ∀ l ∈ p.span, ∀ y, form G l z y = 0

variable {p i} (h : p.Good i)
include h

theorem Good.radical : Radical G χ p.span (realSpace i.K) :=
  radical_of_rat G χ p.contains h.passive h.middle

theorem Good.period (n : Z s) :
    (i.re (realZ n), (0 : MidFreq G)) = shiftVector G χ (i.iz n) := by
  rw [shiftVector,i.cast,primitive_period G χ i h.passive]

theorem Good.affine_shift (n : Z s) :
    ∃ (c : ℝ) (L : Cover G →+ ℝ), ∀ x,
      p.signal (x+(i.re (realZ n),0)) = Gowers.e (c + L x) * p.signal x := by
  have hm : realZ (i.iz n) ∈ realSpace i.K := by
    rw [← i.range_eq,← i.cast]
    exact LinearMap.mem_range_self _ _
  obtain ⟨L,hL⟩ := radical_affine G χ U h.radical hm p.origin
  refine ⟨q G χ (realZ (i.iz n)),L,fun x => ?_⟩
  rw [h.period,p.signal_shift]
  by_cases hx : x ∈ p.kept
  · rw [hL x (p.kept_coset hx)]
  · simp only [signal,Set.indicator_of_notMem hx,mul_zero]

theorem Good.periodic_two (n : Z s) (a b : Cover G) :
    Function.Periodic (delta a (delta b p.signal)) (i.re (realZ n),0) := by
  obtain ⟨c,L,H⟩ := h.affine_shift n
  have he (x : Cover G) : delta b p.signal (x+(i.re (realZ n),0)) =
      conj (Gowers.e (L b)) * delta b p.signal x := by
    rw [delta,add_right_comm x,H,H,delta,map_add]
    rw [show c + (L x + L b) = (c+L x) + L b by ring,Twist.phase_add (c+L x) (L b),
      map_mul,map_mul]
    linear_combination conj (Gowers.e (L b)) * p.signal x * conj (p.signal (x+b)) *
      Lifted.unit_right (Twist.phase_norm (c + L x))
  intro x
  conv_lhs => rw [delta,add_right_comm x,he,he,map_mul]
  conv_rhs => rw [delta]
  linear_combination delta b p.signal x * conj (delta b p.signal (x+a)) *
    Lifted.unit_right (show ‖conj (Gowers.e (L b))‖ = 1 by rw [Complex.norm_conj,Twist.phase_norm])

theorem Good.radial (hf : ∀ x, ‖f x‖ ≤ 1) :
    Lifted.Radial (M G χ) (gaugePhase G χ U) p.signal (v i) := by
  have he (y z : Torus s) : v (m := count G 2) i y + v i z =
      v i (y+z) + (i.re (realZ (Ext.carry y z)),0) := by
    have ht : Ext.rep y + Ext.rep z = Ext.rep (y+z) + realZ (Ext.carry y z) := by
      ext j
      simp only [Pi.add_apply, realZ, Ext.carry_eq]
      ring
    simp only [v,Prod.mk_add_mk,← map_add,ht]
  refine ⟨p.data hf, (i.re.continuous_of_finiteDimensional.measurable.comp
    (Ext.measurable_rep _)).prodMk measurable_const,?_,?_⟩
  · intro y z
    rw [← map_add,he,h.period,shift_lift]
  · intro y z a b x
    rw [add_assoc x,he,← add_assoc]
    exact (h.periodic_two (Ext.carry y z) a b _).symm

theorem Good.gauge (hf : ∀ x, ‖f x‖ ≤ 1) :
    Lifted.Gauge (M G χ) p.signal (v i) (β i (gaugeForm G χ U p.origin)) := by
  apply Lifted.Gauge.of_support (h.radial hf)
  · let B := gaugeForm G χ U p.origin
    have he : Continuous (fun y : Horiz G × Horiz G => B y.1 y.2) := by
      let e := Pi.basisFun ℝ (Fin (count G 1))
      have he (y : Horiz G × Horiz G) : B y.1 y.2 = ∑ j, y.1 j * B (e j) y.2 := by
        conv_lhs => rw [← e.sum_repr y.1]
        simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,
          smul_eq_mul,e,Pi.basisFun_repr]
      simp_rw [he]
      exact continuous_finsetSum _ fun j _ => (continuous_apply j |>.comp continuous_fst).mul
        ((B (e j)).continuous_of_finiteDimensional.comp continuous_snd)
    let g : Torus s × Cover G → Horiz G × Horiz G := fun y =>
      (y.2.1,i.re (Ext.rep y.1))
    have hg : Measurable g := (measurable_fst.comp measurable_snd).prodMk
      (i.re.continuous_of_finiteDimensional.measurable.comp
        ((Ext.measurable_rep _).comp measurable_fst))
    change Measurable ((fun y : Horiz G × Horiz G => B y.1 y.2) ∘ g)
    exact he.measurable.comp hg
  · intro z x y
    simp only [β,Prod.fst_add,map_add,LinearMap.add_apply]
  · intro z n x hx
    have hmem : x ∈ p.kept := by
      by_contra hx'
      exact hx (Set.indicator_of_notMem hx' _)
    have hz : i.re (Ext.rep z) ∈ realSpace i.K := by
      rw [← i.range_eq]
      exact LinearMap.mem_range_self _ _
    exact gaugePhase_bilinear G χ U h.radical hz (p.kept_coset hmem) n

#print axioms Good.radial
#print axioms Good.gauge
end Cyclic.Sharp.Vertical.Packet
end
