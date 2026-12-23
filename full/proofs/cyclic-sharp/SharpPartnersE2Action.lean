import SharpPartnersE2Defs
import SharpPartnersBundleGroup
import SharpGowersRadical

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical ENNReal Matrix
namespace Cyclic.Sharp
set_option autoImplicit false
namespace Lifted.E2
open Coord Vertical
open scoped ComplexConjugate InnerProductSpace

variable {d m s n : ℕ} {M : Mat d m} {P : Z d → Cover d m → ℝ}
variable {Q : Cover d m → ℂ} {i : Primitive d s} {b : LinearMap.BilinForm ℝ (Vec d)}
variable {τ : Z s →+ Ext.Dual M}

abbrev Param (s : ℕ) (M : Mat d m) := Vec s × Ext.Dual M

def shift (i : Primitive d s) (a : Param s M) : Cover d m := (i.re a.1,0)

def factor (i : Primitive d s) (b : LinearMap.BilinForm ℝ (Vec d))
    (a : Param s M) (x : Cover d m) : ℂ :=
  Gowers.e (-(b x.1 (i.re a.1))) * Ext.char a.2 (Ext.lift M x)

def raw (Q : Cover d m → ℂ) (i : Primitive d s) (b : LinearMap.BilinForm ℝ (Vec d))
    (a : Param s M) (x : Cover d m) : ℂ :=
  factor i b a x * Q (x + shift i a)

def orbit (Q : Cover d m → ℂ) (i : Primitive d s) (b : LinearMap.BilinForm ℝ (Vec d))
    (a : Bundle τ) (x : Ext M) : ℂ :=
  raw Q i b (Bundle.sectionRep a) (Ext.sectionRep x)

lemma shift_add (i : Primitive d s) (a c : Param s M) :
    shift i (a+c) = shift i a + shift i c := by simp [shift]

lemma factor_norm (i : Primitive d s) (b : LinearMap.BilinForm ℝ (Vec d))
    (a : Param s M) (x : Cover d m) : ‖factor i b a x‖ = 1 := by
  rw [factor,norm_mul,Twist.phase_norm,Ext.norm_char,one_mul]

lemma factor_add_left (i : Primitive d s) (b : LinearMap.BilinForm ℝ (Vec d))
    (a c : Param s M) (x : Cover d m) :
    factor i b (a+c) x = factor i b a x * factor i b c x := by
  simp only [factor,Prod.fst_add,Prod.snd_add,map_add,neg_add,Twist.phase_add,Ext.char_add_left]
  ring

lemma factor_add (i : Primitive d s) (b : LinearMap.BilinForm ℝ (Vec d))
    (a : Param s M) (x y : Cover d m) :
    factor i b a (x+y) = factor i b a x * factor i b a y := by
  simp only [factor,Prod.fst_add,map_add,LinearMap.add_apply,neg_add,Twist.phase_add,Ext.char_add]
  ring

lemma projective (hp : Period M Q i b τ) (a : Param s M) (n : Z s) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x, raw Q i b (a + Bundle.lattice τ n) x =
      c * raw Q i b a x := by
  obtain ⟨c,hc,he⟩ := hp n
  let l := Bundle.lattice τ n
  have ht (y : Cover d m) : Q (y + shift i l) = c * conj (factor i b l y) * Q y := by
    rw [factor,map_mul,Gowers.e_neg,Complex.conj_conj,← mul_assoc]
    exact he y
  refine ⟨c * conj (factor i b l (shift i a)), by
    rw [norm_mul,Complex.norm_conj,factor_norm,hc,one_mul],?_⟩
  intro x
  change raw Q i b (a+l) x = _
  rw [raw,shift_add,← add_assoc,ht,factor_add_left,factor_add,map_mul,raw]
  linear_combination factor i b a x * c * conj (factor i b l (shift i a)) * Q (x + shift i a) *
    Twist.unit_cancel (factor_norm i b l x)

lemma raw_pair (Q : Cover d m → ℂ) (i : Primitive d s) (b : LinearMap.BilinForm ℝ (Vec d))
    (a c : Param s M) (x : Cover d m) :
    conj (raw Q i b (a+c) x) * raw Q i b c x =
      factor i b a (shift i c) * (conj (factor i b a (x+shift i c)) *
        Gowers.delta (shift i a) Q (x+shift i c)) := by
  rw [raw,raw,factor_add_left,shift_add,add_comm (shift i a),← add_assoc,
    map_mul,map_mul,factor_add,map_mul,Gowers.delta]
  have hc := Twist.unit_cancel (factor_norm i b c x)
  have ha := Twist.unit_cancel (factor_norm i b a (shift i c))
  linear_combination conj (factor i b a x) * Q (x + shift i c) *
    conj (Q (x + shift i c + shift i a)) * (hc - ha)

lemma section_pair (hg : Gauge M Q (v i) (β i b)) (a : Bundle τ) (x : Cover d m) :
    conj (factor i b (Bundle.sectionRep a) x) *
      Gowers.delta (shift i (Bundle.sectionRep a)) Q x =
    correctedK M Q (v i) (β i b) a.base (Ext.lift M x) *
      conj (Ext.char a.label (Ext.lift M x)) := by
  rw [hg.lift,modulated,factor,map_mul,Gowers.e_neg,Complex.conj_conj]
  unfold shift Bundle.sectionRep v β
  dsimp only
  ring

#print axioms projective
#print axioms raw_pair


theorem orbit_overlap (hg : Gauge M Q (v i) (β i b)) (hp : Period M Q i b τ)
    (a c : Bundle τ) :
    ‖∫ x, conj (orbit Q i b a x) * orbit Q i b c x ∂Ext.μ M‖^2 = weight M Q i b τ (a-c) := by
  let A := Bundle.sectionRep (a-c)
  let C := Bundle.sectionRep c
  let d := shift i C
  let K := fun x => correctedK M Q (v i) (β i b) (a-c).base x * conj (Ext.char (a-c).label x)
  have hl : Bundle.lift τ (A+C) = Bundle.lift τ (Bundle.sectionRep a) := by
    simp [A,C]
  obtain ⟨k,hk⟩ := (Bundle.lift_eq_iff τ _ _).mp hl
  obtain ⟨z,hz,hp'⟩ := projective hp (Bundle.sectionRep a) k
  have he (x : Ext M) :
      conj z * (conj (orbit Q i b a x) * orbit Q i b c x) =
      factor i b A d * K (x + Ext.lift M d) := by
    have h := raw_pair Q i b A C (Ext.sectionRep x)
    rw [hk,hp',map_mul,mul_assoc,section_pair hg (a-c),map_add,Ext.lift_sectionRep] at h
    exact h
  have hh := integral_congr_ae (μ := Ext.μ M) (Eventually.of_forall he)
  rw [integral_const_mul,integral_const_mul,integral_add_right_eq_self] at hh
  have h := congrArg norm hh
  rw [norm_mul,norm_mul,factor_norm,Complex.norm_conj,hz,one_mul,one_mul] at h
  exact congrArg (fun y : ℝ => y^2) h

#print axioms orbit_overlap

end Lifted.E2
end Cyclic.Sharp
end
