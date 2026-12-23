import SharpCoordHaarDefs

/-! Volume preservation for arbitrary triangular coordinate translations.
Each shear is conjugate to a translation depending on the remaining variables.
Higher coordinates are changed first, so earlier coordinates are still intact. -/
noncomputable section
namespace Cyclic.Coord
open MeasureTheory
set_option autoImplicit false
variable {d : ℕ}

lemma preserving_shear (i : Fin d) (f : Vec d → ℝ) (hf : Measurable f)
    (he : ∀ x y, (∀ j, j < i → x j = y j) → f x = f y) :
    MeasurePreserving (fun x => Function.update x i (x i + f x)) volume volume := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
    have hp : MeasurePreserving e volume ((volume : Measure ℝ).prod (volume : Measure (Vec n))) :=
      volume_preserving_piFinSuccAbove _ _
    let b := fun y : Vec n => f (e.symm (0,y))
    have hb : Measurable b := hf.comp (e.symm.measurable.comp
      (measurable_const.prodMk measurable_id))
    have hT : MeasurePreserving (fun z : Vec n × ℝ => (z.1,z.2+b z.1))
        ((volume : Measure (Vec n)).prod volume) (volume.prod volume) :=
      (MeasurePreserving.id _).skew_product (g := fun y u => u + b y)
        (measurable_snd.add (hb.comp measurable_fst))
        (Filter.Eventually.of_forall fun y => (measurePreserving_add_right volume (b y)).map_eq)
    have h := hp.symm.comp (Measure.measurePreserving_swap.comp
      (hT.comp (Measure.measurePreserving_swap.comp hp)))
    have heq : (⇑e.symm ∘ Prod.swap ∘ (fun z : Vec n × ℝ => (z.1,z.2+b z.1)) ∘
        Prod.swap ∘ ⇑e) = (fun x => Function.update x i (x i+f x)) := by
      funext x
      have hb' : b (e x).2 = f x := by
        apply he
        intro j hj
        change i.insertNth (α := fun _ => ℝ) 0 (i.removeNth x) j = _
        rw [Fin.insertNth_removeNth, Function.update_of_ne hj.ne]
      apply e.injective
      simp only [Function.comp_apply,Prod.fst_swap,Prod.snd_swap,hb',e.apply_symm_apply]
      apply Prod.ext
      · exact (Function.update_self i _ x).symm
      funext j
      exact (Function.update_of_ne (i.succAbove_ne j) (x i + f x) x).symm
    rw [← heq]
    exact h

theorem preserving_triangular (T : Vec d → Vec d) (hm : Measurable T)
    (he : ∀ i x y, (∀ j, j < i → x j = y j) → T x i - x i = T y i - y i) :
    MeasurePreserving T volume volume := by
  let part := fun (n : ℕ) (x : Vec d) (j : Fin d) => if n ≤ j.val then T x j else x j
  have hp (n : ℕ) (hn : n ≤ d) : MeasurePreserving (part n) volume volume := by
    induction hn using Nat.decreasingInduction with
    | self =>
      have h : part d = id := by funext x j; simp [part,j.isLt.not_ge]
      rw [h]
      exact MeasurePreserving.id _
    | of_succ n hn ih =>
      let i : Fin d := ⟨n,hn⟩
      let f := fun x : Vec d => T x i - x i
      have hf : Measurable f := ((measurable_pi_apply i).comp hm).sub (measurable_pi_apply i)
      have hs := preserving_shear i f hf (he i)
      have eq : part n = (fun x => Function.update x i (x i + f x)) ∘ part (n+1) := by
        funext x j
        have ef : f (part (n+1) x) = f x := by
          apply he i
          intro k hk
          exact if_neg (by change k.val < n at hk; omega)
        rw [Function.comp_apply,ef]
        by_cases h : j = i
        · subst j
          rw [Function.update_self]
          simp [part,f,i]
        rw [Function.update_of_ne h]
        have hj : j.val ≠ n := fun hh => h (Fin.ext hh)
        simp only [part, show n ≤ j.val ↔ n+1 ≤ j.val by omega]
      rw [eq]
      exact hs.comp ih
  simpa [part] using hp 0 (Nat.zero_le _)

namespace Model
variable (G : Model d)

lemma agree_lower {x y : Vec d} (i : Fin d) (h : ∀ j, j < i → x j = y j) :
    G.Agree (G.w i) x y :=
  fun j hj => h j (lt_of_not_ge (fun hij => hj.not_ge (G.sorted hij)))

theorem volume_left (g : Vec d) : MeasurePreserving (G.mul g) volume volume := by
  refine preserving_triangular _ (G.continuous_mul.comp
    (continuous_const.prodMk continuous_id)).measurable ?_
  intro i x y h
  have e := G.cross_congr (G.law i) (x := g) (x' := g) (fun _ _ => rfl)
    (G.agree_lower i h)
  linarith

theorem volume_right (g : Vec d) : MeasurePreserving (fun x => G.mul x g) volume volume := by
  refine preserving_triangular _ (G.continuous_mul.comp
    (continuous_id.prodMk continuous_const)).measurable ?_
  intro i x y h
  have e := G.cross_congr (G.law i) (y := g) (y' := g)
    (G.agree_lower i h) (fun _ _ => rfl)
  linarith

#print axioms volume_left
#print axioms volume_right
end Model
end Cyclic.Coord
