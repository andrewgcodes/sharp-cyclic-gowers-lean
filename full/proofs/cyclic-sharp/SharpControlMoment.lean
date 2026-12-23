import SharpControlSynthesis
import SharpDescentClip

/-! Exact first and second moments on each horizontal fibre. -/
noncomputable section
namespace Cyclic.Sharp.Vertical.Packet
open Coord MeasureTheory UnitAddTorus Finset Filter
open scoped Classical Matrix ComplexConjugate
set_option autoImplicit false
variable {d N s : ℕ} {G : Model d} {χ : Z (count G 3)} {f : Regular.Readout G}
  {U : Split (M G χ)} {p : Packet G f χ U N} {i : Primitive (count G 1) s}
  (S : Finset (MidFreq G))

lemma trig_moment {m : ℕ} (W : Finset (Z m)) (c : Poly m) :
    (∫ x, ‖trig W c x‖^2 ∂haar m) = ∑ j ∈ W, ‖c j‖^2 := by
  have h : MemLp (trig W c) 2 (haar m) :=
    (trig_continuous W c).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have he (x : Torus m) :
      ((‖trig W c x‖^2:ℝ):ℂ) = trig W c x * conj (trig W c x) := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp only [he,Readout.trig_pair h,Complex.ofReal_sum]
  exact sum_congr rfl fun j hj => by
    rw [trig_coeff _ _ hj,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

def amp (p : Packet G f χ U N) (i : Primitive (count G 1) s)
    (a : Horiz G) (l : MidFreq G) :=
  p.trunc i S (a,l) * conj (Gowers.e (Γ G χ U (a,l)))

lemma amp_norm (p : Packet G f χ U N) (i : Primitive (count G 1) s)
    (a : Horiz G) (l : MidFreq G) :
    ‖p.amp S i a l‖ = ‖p.trunc i S (a,l)‖ := by
  rw [amp,norm_mul,Complex.norm_conj,Twist.phase_norm,mul_one]

lemma summand_at (p : Packet G f χ U N) (i : Primitive (count G 1) s)
    (a : Horiz G) (b : Torus (count G 2)) (c : Torus (count G 3)) (l : MidFreq G) :
    p.summand i S (point G a (Ext.rep b) (Ext.rep c)) l =
      p.amp S i a l * mFourier l b * mFourier χ c := by
  simp only [summand,SparseChart.terms,SparseChart.phase,part_one,part_two,part_three,
    amp,mFourier_rep,sub_eq_add_neg,Twist.phase_add,Gowers.e_neg]
  ring

namespace Flat
variable (h : p.Flat i)

lemma write_at (a : Horiz G) (b : Torus (count G 2)) (c : Torus (count G 3)) :
    h.write S (Q G a b c) =
      trig (indices G χ U a S) (p.amp S i a) b * mFourier χ c := by
  rw [Q,h.write_project,sumCover,part_one,trig,sum_mul]
  exact sum_congr rfl fun l _ => p.summand_at S i a b c l

lemma second_moment (a : Horiz G) :
    (∫ b, ∫ c, ‖h.write S (Q G a b c)‖^2 ∂haar (count G 3) ∂haar (count G 2)) =
      ∑ l ∈ indices G χ U a S, ‖p.trunc i S (a,l)‖^2 := by
  simp only [h.write_at S,norm_mul,mFourier_unit,mul_one,integral_const,probReal_univ,
    one_smul,trig_moment,amp_norm]

lemma first_moment (a : Horiz G) :
    (∫ b, ∫ c, f (Q G a b c) * conj (h.write S (Q G a b c))
      ∂haar (count G 3) ∂haar (count G 2)) =
      ∑ l ∈ indices G χ U a S, gauged G f χ U (a,l) * conj (p.trunc i S (a,l)) := by
  have hm : MemLp (topMode G f a χ) 2 (haar (count G 2)) :=
    ((continuous_topMode G f.continuous χ).comp
      (f := fun b => (a,b)) (continuous_const.prodMk continuous_id)).memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  let w := trig (indices G χ U a S) (p.amp S i a)
  have he (b : Torus (count G 2)) :
      (∫ c, f (Q G a b c) * conj (h.write S (Q G a b c)) ∂haar (count G 3)) =
        topMode G f a χ b * conj (w b) := by
    rw [topMode_eq,← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun c => ?_)
    dsimp only
    rw [h.write_at,map_mul,mul_comm (conj (w b)),mul_assoc]
  simp only [he]
  unfold w
  rw [Readout.trig_pair hm]
  apply sum_congr rfl
  intro l _
  change conj (p.amp S i a l) * mode G f a l χ = _
  simp only [amp,map_mul,starRingEnd_self_apply,gauged,rawMode]
  ring

#print axioms write_at
#print axioms first_moment
#print axioms second_moment
end Flat
end Cyclic.Sharp.Vertical.Packet
