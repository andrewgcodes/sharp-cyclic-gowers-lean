import SharpCoordCycle
import SharpCoordShiftDefs

/-! The weight-k leading difference ignores every product correction
in which either input has lost one degree. In particular it is unchanged
by the two constant translations used to center a periodic curve. -/
noncomputable section
namespace Cyclic.Sharp.Balance
open Coord Vertical
open scoped Classical
set_option autoImplicit false
variable {d p : ℕ} {G : Model d}

open Finset

def Lower (G : Model d) (g : ℤ → Vec d) : Prop :=
  ∀ i, curveGrading.deg (G.w i - 1) (fun n => g n i)

lemma lower_const (G : Model d) (x : Vec d) : Lower G (fun _ => x) :=
  fun i => curveGrading.const (x i)

lemma cross_lower {k : ℕ} {f : Vec d → Vec d → ℝ} {g h : ℤ → Vec d}
    (hf : Cross G.w k f) (hg : G.Curve g) (hh : G.Curve h) (hl : Lower G g ∨ Lower G h) :
    curveGrading.deg (k-1) (fun n => f (g n) (h n)) := by
  induction hf with
  | zero => exact curveGrading.const 0
  | pair i j =>
    rcases hl with h'|h'
    · exact curveGrading.mono (by have := G.positive i; omega :
        (G.w i-1)+G.w j ≤ G.w i+G.w j-1) (curveGrading.mul (h' i) (hh j))
    exact curveGrading.mono (by have := G.positive j; omega :
      G.w i+(G.w j-1) ≤ G.w i+G.w j-1) (curveGrading.mul (hg i) (h' j))
  | @left k f i hf ih =>
    by_cases hk : k = 0
    · have hz (n : ℤ) : f (g n) (h n) = 0 :=
        G.cross_vanish hf (G.level_one _) (G.level_one _) (by omega)
      simp only [hz,mul_zero]
      exact curveGrading.const 0
    exact curveGrading.mono (by omega : G.w i+(k-1) ≤ G.w i+k-1)
      (curveGrading.mul (hg i) ih)
  | @right k f i hf ih =>
    by_cases hk : k = 0
    · have hz (n : ℤ) : f (g n) (h n) = 0 :=
        G.cross_vanish hf (G.level_one _) (G.level_one _) (by omega)
      simp only [hz,mul_zero]
      exact curveGrading.const 0
    exact curveGrading.mono (by omega : G.w i+(k-1) ≤ G.w i+k-1)
      (curveGrading.mul (hh i) ih)
  | scale q _ ih => exact curveGrading.scale _ ih
  | add _ _ ih ig => exact curveGrading.add ih ig
  | mono h _ ih => exact curveGrading.mono (Nat.sub_le_sub_right h 1) ih

lemma lead_lower {g h : ℤ → Vec d} {k : ℕ} {i : Fin d} (hk : 1 ≤ k) (hk' : k ≤ 3)
    (hlo : curveGrading.deg (k-1) (fun n => g n i - h n i)) :
    lead k g i = lead k h i := by
  obtain ⟨c,hc⟩ := curve_expansion hlo
  have he (n : ℤ) : g n i = (∑ j ∈ range (k-1+1), c j * (n:ℝ)^j) + h n i :=
    sub_eq_iff_eq_add.mp (hc n)
  interval_cases k <;>
    norm_num [lead,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,he,sum_range_succ] <;> ring

lemma lead_affine {g : ℤ → Vec d} (hg : G.Curve g) (a b : ℤ) (k : ℕ) (i : Fin d)
    (hi : G.w i = k) :
    lead k (fun n => g (a+n*b)) i = (b:ℝ)^k * lead k g i := by
  have h : curveGrading.deg k (fun n => g n i) := hi ▸ hg i
  obtain ⟨c,hc⟩ := curve_expansion h
  have hk := hi ▸ G.positive i
  have hk' := hi ▸ G.degree i
  interval_cases k <;>
    norm_num [lead,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hc,sum_range_succ] <;> ring

lemma lead_const_mul {g : ℤ → Vec d} (hg : G.Curve g) (x : Vec d) (i : Fin d) :
    lead (G.w i) (fun n => G.mul x (g n)) i = lead (G.w i) g i := by
  apply lead_lower (G.positive i) (G.degree i)
  have h := cross_lower (G.law i) (G.curve_const x) hg (.inl (lower_const G x))
  convert curveGrading.add h (curveGrading.const (x i)) using 1
  funext n
  ring

lemma lead_mul_const {g : ℤ → Vec d} (hg : G.Curve g) (x : Vec d) (i : Fin d) :
    lead (G.w i) (fun n => G.mul (g n) x) i = lead (G.w i) g i := by
  apply lead_lower (G.positive i) (G.degree i)
  have h := cross_lower (G.law i) hg (G.curve_const x) (.inr (lower_const G x))
  convert curveGrading.add h (curveGrading.const (x i)) using 1
  funext n
  ring

lemma center_lead {g : ℤ → Vec d} (hg : G.Curve g)
    (hp : ∀ x y : ℤ, (x:ZMod p) = (y:ZMod p) → G.EquivMod (g x) (g y))
    (k : ℕ) (i : Fin d) (hi : G.w i = k) :
    lead k (center hg hp).path i = lead k g i := by
  subst k
  exact (lead_mul_const ((G.curve_const _).mul hg) _ i).trans (lead_const_mul hg _ i)

theorem normalize {g : ℤ → Vec d} (hg : G.Curve g)
    (hp : ∀ x y : ℤ, (x:ZMod p) = (y:ZMod p) → G.EquivMod (g x) (g y)) :
    ∃ x ∈ Set.Icc (0:Vec d) 1, ∃ f : Cycle G p,
      (∀ n, G.project (G.mul x (f.path n)) = G.project (g n)) ∧
      ∀ k i, G.w i = k → lead k f.path i = lead k g i :=
  ⟨_,cellRep_mem G (g 0),center hg hp,center_project hg hp,center_lead hg hp⟩

lemma Cycle.shift_lead (g : Cycle G p) (h : ℤ) (k : ℕ) (i : Fin d) (hi : G.w i = k) :
    lead k (g.shift h).path i = lead k g.path i := by
  refine (center_lead (curve_shift g.curve h) (g.shift_periodic h) k i hi).trans ?_
  simpa only [mul_one,Int.cast_one,one_pow,one_mul,add_comm h]
    using lead_affine g.curve h 1 k i hi

#print axioms cross_lower
#print axioms lead_affine
#print axioms normalize
#print axioms Cycle.shift_lead
end Cyclic.Sharp.Balance
