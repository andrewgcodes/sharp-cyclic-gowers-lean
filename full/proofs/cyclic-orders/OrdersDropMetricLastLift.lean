import OrdersDropMetricLastQuad

/-! Lift simultaneous replacements at the last coordinate through all
prefixes. Defect prototypes are actual differences of replaced slices. -/
noncomputable section
namespace Cyclic.Orders.Drop.Metric.Last
open Finset Sharp Cube Ordered Coefficients Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
variable {H V : Type} [AddCommGroup H] [AddCommGroup V]
  {m n l L : ℕ} {B C : Balls V} {F : Row (m+1) H V} {G : Tab m 0 H V}

omit [AddCommGroup H] in
lemma snocTag {Q : V → Prop} (hf : PrefixErr (m+1) n Q F) :
    Err m 0 n Q (snocTable F) := by
  obtain ⟨f,hg,h⟩ := unpack hf
  exact ⟨snocTable f,snocTable_err.mpr hg,fun _ _ _ => h _⟩

omit [AddCommGroup H] in
lemma snocErr {Q : V → Prop} (hf : Err m 0 n Q (snocTable F)) :
    ∃ g, D (m+1) n g ∧ ∀ z, Q (F z - g z) := by
  obtain ⟨f,hg,h⟩ := hf
  obtain ⟨g,rfl⟩ := snocTable_surjective f
  refine ⟨g,snocTable_err.mp hg,fun z => ?_⟩
  simpa only [snocTable,Fin.snoc_init_self] using h (Fin.init z) (z (Fin.last m)) Fin.elim0

lemma linePalette (hf : chain B (m+1) n F) (p : Fin m → H) :
    Palette B n (fun x => F (Fin.snoc p x)) := by
  induction m with
  | zero =>
    obtain ⟨_,P,hP,h⟩ := chain_succ.mp hf
    refine ⟨fun i => P i Fin.elim0,fun a b => ?_⟩
    obtain ⟨i,hi⟩ := h a b
    refine ⟨i,?_⟩
    change B.near n ((slice F a + slice F b - slice F (a+b) - P i) Fin.elim0) at hi
    rw [Subsingleton.elim p Fin.elim0]
    simpa only [Pi.sub_apply,Pi.add_apply,slice_empty] using hi
  | succ m ih =>
    have h := ih ((chain_succ.mp hf).1 (p 0)) (Fin.tail p)
    simpa only [slice,Fin.cons_snoc_eq_snoc_cons,Fin.cons_self_tail] using h

omit [AddCommGroup H] in
lemma suffixErr {Q : V → Prop} (hg : ∀ p, Err 0 0 l Q (fun _ => G p)) :
    Err m 0 l Q G := by
  induction m with
  | zero =>
    have he : G = fun _ => G Fin.elim0 := funext fun p => congrArg G (Subsingleton.elim _ _)
    rw [he]
    exact hg _
  | succ m ih =>
    refine err_succ.mpr ⟨fun _ => 0,fun a => ⟨⟨0,by positivity⟩,?_⟩⟩
    rw [sub_zero]
    exact ih fun p => hg _

variable [Module ℚ V]

def factor : ℕ → ℕ
  | 0 => 1
  | m+1 => 3*factor m+8

lemma factor_ge (m : ℕ) : 1 ≤ factor m := by cases m <;> rw [factor]; omega

lemma lift (hf : chain B (m+1) n F) (hl : n ≤ l) (h1 : 1 ≤ l)
    (hc : ∀ x, B.near n x → C.near l x)
    (hg : ∀ p, Base 0 l L (C.near l) (G p))
    (he : ∀ p, Err 0 0 l (C.near l) (fun _ => (snocTable F - G) p)) :
    Coefficients.Table m 0 (factor m*l) (factor m*l*L) (C.near (factor m*l)) G := by
  induction m with
  | zero =>
    rw [factor,one_mul,table_zero]
    exact (hg _).mono le_rfl (Nat.le_mul_of_pos_left _ h1) (fun _ h => h)
  | succ m ih =>
    obtain ⟨hF,P,_,hp⟩ := chain_succ.mp hf
    let R := fun x => Ordered.slice G x
    have hr (a) : Coefficients.Table m 0 (factor m*l) (factor m*l*L) (C.near (factor m*l)) (R a) := by
      apply ih (hF a) (fun p => hg (Fin.cons a p))
      intro p
      rw [←slice_snocTable]
      exact he (Fin.cons a p)
    let D := fun a b => R a + R b - R (a+b)
    have hb := table_bounds (H:=H) C m 0 L
    have he' (a) : Err m 0 l (C.near l) (snocTable (slice F a) - R a) := by
      rw [←slice_snocTable]
      exact suffixErr fun p => he (Fin.cons a p)
    have err := err_bounds (H:=H) C m 0
    have hd (a b) : ∃ i, Err m 0 (4*l) (C.near (4*l)) (D a b - snocTable (P i)) := by
      obtain ⟨i,hi⟩ := hp a b
      have hh := err.sub ((snocTag hi).mono hl hc)
        (err.sub (err.add (he' a) (he' b)) (he' (a+b)))
      refine ⟨i,?_⟩
      convert err.mono hh (show l+(l+l+l) ≤ 4*l by omega) using 1
      funext p x z
      simp only [D,snocTable,Pi.sub_apply,Pi.add_apply]
      abel
    choose k hk using hd
    let J := factor (m+1)*l
    have hJ : J = factor m*l + factor m*l + factor m*l + 8*l := by
      unfold J
      rw [factor]; ring
    have hs (i : Ordered.Idx n) : ∃ W, Coefficients.Table m 0 J (J*L) (C.near J) W ∧
        ∀ a b, k a b = i → Err m 0 J (C.near J) (D a b - W) := by
      by_cases h : ∃ x y, k x y = i
      · obtain ⟨x,y,rfl⟩ := h
        refine ⟨D x y,hb.mono (hb.sub (hb.add (hr x) (hr y)) (hr (x+y))) (by omega),
          fun a b hab => ?_⟩
        have hu := hk a b
        rw [hab] at hu
        have hv := err.sub hu (hk x y)
        rw [sub_sub_sub_cancel_right] at hv
        exact err.mono hv (by omega)
      · exact ⟨0,hb.zero _,fun a b hab => (h ⟨a,b,hab⟩).elim⟩
    choose W hw hW using hs
    have hle : n+0 ≤ J := by omega
    refine table_succ.mpr ⟨fun a => hb.mono (hr a) (by change _ ≤ J; omega),
      fun i => W (pairDecode hle i).1,fun i => hw _,fun a b => ?_⟩
    obtain ⟨i,hi⟩ := pair_surj hle (k a b,⟨0,by positivity⟩)
    exact ⟨i,hW _ a b (by rw [hi])⟩

end Cyclic.Orders.Drop.Metric.Last
end
