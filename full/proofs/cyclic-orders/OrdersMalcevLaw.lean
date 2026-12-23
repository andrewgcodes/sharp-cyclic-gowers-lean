import OrdersMalcevModel
import OrdersControlMalcev
import OrdersBracketMalcev
import OrdersFibreMalcev

/-! Weighted polynomiality from the group and chart axioms.
Each ordered input is a product of one-parameter polynomial maps.
Their product has the required differences. Integer values give
rational Newton coefficients, and continuity extends the identity. -/
noncomputable section
namespace Cyclic.Orders.Nil.Malcev
open scoped BigOperators
set_option autoImplicit false
variable {d : ℕ} {H X I : Type} [Group H]

private lemma zero_diffs (T : Directions X I) (l : List I) :
    T.diffs (fun _ => 0) l = fun _ => 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have e : T.diff i (fun _ => 0) = fun _ => 0 := funext fun _ => sub_self _
    rw [Directions.diffs,e,ih]

private lemma constant_diffs (T : Directions X I) (c : ℝ) (i : I) (l : List I) :
    T.diffs (fun _ => c) (i::l) = fun _ => 0 := by
  have e : T.diff i (fun _ => c) = fun _ => 0 := funext fun _ => sub_self _
  rw [Directions.diffs,e,zero_diffs]

private def entry (b : Bool) (i : Fin d) (x : Vec d × Vec d) : ℝ :=
  if b then x.1 i else x.2 i

private lemma entry_degree (w : Fin d → ℕ) (b : Bool) (i : Fin d) :
    (axes w).Degree (w i) (entry b i) := by
  intro l hl
  cases l with
  | nil => simp [Directions.cost] at hl
  | cons j l =>
    obtain ⟨c,j,t⟩ := j
    have e : (axes w).diff (c,j,t) (entry b i) =
        fun _ => if b = c then axis j t i else 0 := by
      funext x
      cases b <;> cases c <;> simp [Directions.diff,axes,entry]
    rw [Directions.diffs,e]
    cases l with
    | nil =>
      have h : i ≠ j := by
        intro he
        subst j
        simp [Directions.cost,axes] at hl
      simp [Directions.diffs,axis,h]
    | cons a l => rw [constant_diffs]; exact fun _ => rfl

namespace Frame
variable (P : Frame d H)

private lemma factor_product {T : Directions X I} (l : List (X → H))
    (hl : ∀ f ∈ l, T.Poly P 0 f) : T.Poly P 0 l.prod := by
  induction l with
  | nil =>
    have he (s : List I) : T.iter (1 : X → H) s = 1 := by
      induction s with
      | nil => rfl
      | cons i s ih =>
        have e : T.shift i (1 : X → H) = 1 := by ext; simp [Directions.shift]
        rw [Directions.iter,e,ih]
    intro s x
    rw [List.prod_nil,he]
    exact Subgroup.one_mem _
  | cons f l ih =>
    exact (hl f (List.mem_cons_self ..)).mul (ih fun g hg => hl g (List.mem_cons_of_mem _ hg))

lemma chart_degree {T : Directions X I} {v : X → Vec d}
    (h : ∀ i, T.Degree (P.w i) (fun x => v x i)) : T.Poly P 0 (fun x => P.chart (v x)) := by
  let f := fun i : Fin d => fun x => P.axis i (Multiplicative.ofAdd (v x i))
  have e : (fun x => P.chart (v x)) = (List.ofFn f).prod := by
    funext x
    have he (l : List (X → H)) : l.prod x = (l.map (fun ψ => ψ x)).prod := by
      induction l with
      | nil => rfl
      | cons a l ih => rw [List.prod_cons,Pi.mul_apply,ih,List.map_cons,List.prod_cons]
    rw [← P.ordered,he,List.map_ofFn]
    rfl
  rw [e]
  apply P.factor_product
  intro g hg
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg
  exact (h i).axis

theorem op_degree (i : Fin d) : (axes P.w).Degree (P.w i)
    (fun x => P.op x.1 x.2 i) := by
  have h : (axes P.w).Poly P 0 (fun x => P.chart x.1) :=
    P.chart_degree (v := Prod.fst) (fun j => entry_degree P.w true j)
  have k : (axes P.w).Poly P 0 (fun x => P.chart x.2) :=
    P.chart_degree (v := Prod.snd) (fun j => entry_degree P.w false j)
  exact (h.mul k).coord i

theorem law : P.Law := by
  intro i
  have h := P.op_degree i
  obtain ⟨g,hg,he⟩ := axes_grid P.positive h (fun x y hx hy => P.op_integer hx hy i)
  have ht := axes_ext P.positive h ((continuous_apply i).comp P.continuous) hg he
  have ew : g = fun x y => P.op x y i := funext fun x => funext fun y => (ht x y).symm
  subst g
  have hz (x : Vec d) : P.op x 0 = x := by simp [op,P.zero]
  have hy (x : Vec d) : P.op 0 x = x := by simp [op,P.zero]
  simpa only [hz,hy,Pi.zero_apply,add_zero] using hg.mixed

theorem curve (h : P.Law) {g : ℤ → H} (hg : integers.Poly P 0 g) :
    (P.model h).Curve (fun z => P.chart.symm (g z)) :=
  fun i => integer_polynomial (hg.coord i)

#print axioms op_degree
#print axioms law
#print axioms curve
end Frame
end Cyclic.Orders.Nil.Malcev
end
