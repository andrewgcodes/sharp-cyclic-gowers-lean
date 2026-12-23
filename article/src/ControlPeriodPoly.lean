import ControlPeriodLaw

/-! Real polynomial lifts and the degree drop in a translated quotient.
All degrees here are in the original weights before suspension. -/
noncomputable section
namespace Cyclic.Control.Period
open Coord Polynomial
set_option autoImplicit false
variable {d k : ℕ} {G : Model d} {p q : ℝ → Vec d}

def realGrade : Grading ℝ where
  deg k f := ∃ P : ℝ[X], P.natDegree ≤ k ∧ ∀ s, f s = P.eval s
  const r := ⟨C r,by simp,by simp⟩
  mono := by
    rintro k l f h ⟨P,hp,e⟩
    exact ⟨P,hp.trans h,e⟩
  add := by
    rintro k f g ⟨P,hp,e⟩ ⟨Q,hq,e'⟩
    exact ⟨P+Q,(natDegree_add_le _ _).trans (max_le hp hq),by simp [e,e']⟩
  mul := by
    rintro k l f g ⟨P,hp,e⟩ ⟨Q,hq,e'⟩
    exact ⟨P*Q,natDegree_mul_le.trans (Nat.add_le_add hp hq),by simp [e,e']⟩

lemma real_id : realGrade.deg 1 (fun s => s) := ⟨X,by simp,by simp⟩

def Regular (G : Model d) (p : ℝ → Vec d) : Prop :=
  ∀ i, realGrade.deg (G.w i) (fun s => p s i)

lemma Regular.mul (hp : Regular G p) (hq : Regular G q) :
    Regular G (fun s => G.mul (p s) (q s)) :=
  realGrade.prod (G := G) (p := p) (q := q) hp hq

lemma Regular.inv (hp : Regular G p) : Regular G (fun s => G.inv (p s)) :=
  realGrade.inv (G := G) (p := p) hp

lemma Regular.shift (hp : Regular G p) (t : ℝ) : Regular G (fun s => p (s+t)) := by
  intro i
  obtain ⟨P,hP,h⟩ := hp i
  simp only [h]
  exact realGrade.eval (realGrade.add real_id (realGrade.const t)) _ hP

lemma regular_stretch {u : ℤ → Vec d} (hu : G.Curve u) (N m : ℕ) :
    ∃ p, Regular G p ∧ ∀ s : ℝ, ∀ z : ℤ, (N:ℝ) * s + (m:ℝ) = z → p s = u z := by
  unfold Model.Curve at hu
  choose P hP e using hu
  refine ⟨fun s i => (P i).eval (N*s + m), fun i => ?_, ?_⟩
  · exact realGrade.eval (realGrade.add (realGrade.scale (N:ℝ) real_id)
      (realGrade.const (m:ℝ))) _ (hP i)
  intro s z hz
  ext i
  simp only [hz,e]

lemma cubic {f : ℝ → ℝ} (hf : realGrade.deg k f) (hk : k ≤ 3) :
    ∃ a b c e : ℝ, (∀ s, f s = a + s*b + s^2*c + s^3*e) ∧
      (k < 1 → b = 0) ∧ (k < 2 → c = 0) ∧ (k < 3 → e = 0) := by
  obtain ⟨P,hP,h⟩ := hf
  refine ⟨P.coeff 0,P.coeff 1,P.coeff 2,P.coeff 3,?_,
    fun he => coeff_eq_zero_of_natDegree_lt (hP.trans_lt he),
    fun he => coeff_eq_zero_of_natDegree_lt (hP.trans_lt he),
    fun he => coeff_eq_zero_of_natDegree_lt (hP.trans_lt he)⟩
  intro s
  rw [h,eval_eq_sum_range' (hP.trans_lt (show k < 4 by omega))]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  ring

lemma degree_drop {f : ℝ → ℝ} (hf : realGrade.deg k f) (hk : k ≤ 3) (t : ℝ) :
    realGrade.deg (k-1) (fun s => f (s+t) - f s) := by
  obtain ⟨a,b,c,e,h,_,hc,he⟩ := cubic hf hk
  have h1 : realGrade.deg (k-1) (fun s => (2*t*c + 3*t^2*e)*s) := by
    by_cases ht : k < 2
    · simp only [hc ht,he (by omega),mul_zero,zero_add,zero_mul]
      exact realGrade.const _
    exact realGrade.mono (by omega) (realGrade.scale _ real_id)
  have h2 : realGrade.deg (k-1) (fun s => (3*t*e)*s^2) := by
    by_cases ht : k < 3
    · simp only [he ht,mul_zero,zero_mul]
      exact realGrade.const _
    exact realGrade.mono (by omega) (realGrade.scale _ (realGrade.pow real_id 2))
  have hd := realGrade.add (realGrade.add (realGrade.const (t*b+t^2*c+t^3*e)) h1) h2
  convert hd using 1
  funext s
  simp only [h]
  ring

lemma cross_change {f} (hf : Cross G.w k f) (hp : Regular G p) (hq : Regular G q) (t : ℝ) :
    realGrade.deg (k-1) (fun s => f (p (s+t)) (q s) - f (p s) (q s)) := by
  have de (i : Fin d) := degree_drop (hp i) (G.degree i) t
  induction hf with
  | zero => simp only [sub_zero]; exact realGrade.const _
  | pair i j =>
    simp only [← sub_mul]
    exact realGrade.mono (by have := G.positive i; omega) (realGrade.mul (de i) (hq j))
  | @left l g i hg ih =>
    by_cases hl : l = 0
    · have hz (x y : Vec d) : g x y = 0 :=
        G.cross_vanish hg (G.level_one x) (G.level_one y) (by omega)
      simp only [hz,mul_zero,sub_zero]
      exact realGrade.const _
    have h1 := realGrade.mul (de i) (realGrade.cross (G := G)
      (p := fun s => p (s+t)) (q := q) hg (hp.shift t) hq)
    have h2 := realGrade.mul (hp i) ih
    have he := realGrade.add (realGrade.mono (show G.w i-1+l ≤ G.w i+l-1 by
      have := G.positive i; omega) h1) (realGrade.mono (by omega) h2)
    convert he using 1
    funext s
    ring
  | @right l g i hg ih =>
    by_cases hl : l = 0
    · have hz (x y : Vec d) : g x y = 0 :=
        G.cross_vanish hg (G.level_one x) (G.level_one y) (by omega)
      simp only [hz,mul_zero,sub_zero]
      exact realGrade.const _
    simp only [← mul_sub]
    exact realGrade.mono (by omega) (realGrade.mul (hq i) ih)
  | scale r _ ih =>
    simp only [← mul_sub]
    exact realGrade.scale _ ih
  | add _ _ ih ig =>
    simp only [add_sub_add_comm]
    exact realGrade.add ih ig
  | mono h _ ih => exact realGrade.mono (Nat.sub_le_sub_right h 1) ih

def difference (G : Model d) (p : ℝ → Vec d) (t s : ℝ) :=
  G.mul (p (s+t)) (G.inv (p s))

lemma Regular.difference_deg (hp : Regular G p) (t : ℝ) (i : Fin d) :
    realGrade.deg (G.w i - 1) (fun s => difference G p t s i) := by
  have h := realGrade.add (degree_drop (hp i) (G.degree i) t)
    (cross_change (G.law i) hp hp.inv t)
  convert h using 1
  funext s
  simp only [difference,Model.mul_inv,Pi.zero_apply]
  ring

lemma quadratic {f : ℝ → ℝ} (hf : realGrade.deg k f) (hk : k ≤ 2) :
    (∀ s, f s = f 0 + s * (f 1 - f 0) + bin s * (f 2 - f 1 - (f 1 - f 0))) ∧
      (k < 1 → f 1 - f 0 = 0) ∧ (k < 2 → f 2 - f 1 - (f 1 - f 0) = 0) := by
  obtain ⟨a,b,c,e,h,hb,hc,he⟩ := cubic hf (by omega)
  have he' := he (by omega)
  refine ⟨fun s => ?_,fun hl => ?_,fun hl => ?_⟩
  · simp only [h,bin,he']; ring
  · simp only [h,he',hb hl,hc (by omega)]; ring
  simp only [h,he',hc hl]; ring

lemma Regular.jet (hp : Regular G p) (t : ℝ) :
    ∃ u : Jet G, u.t = t ∧ ∀ s, u.value s = difference G p t s := by
  let f := difference G p t
  have he (i : Fin d) := quadratic (hp.difference_deg t i) (by have := G.degree i; omega)
  refine ⟨⟨t,f 0,f 1 - f 0,f 2 - f 1 - (f 1 - f 0),?_,?_⟩,rfl,?_⟩
  · exact fun i hi => (he i).2.1 (by omega)
  · exact fun i hi => (he i).2.2 (by omega)
  intro s
  exact funext fun i => ((he i).1 s).symm

#print axioms regular_stretch
#print axioms Regular.difference_deg
#print axioms Regular.jet
end Cyclic.Control.Period
