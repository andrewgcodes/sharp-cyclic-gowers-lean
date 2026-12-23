import OrdersGowersAgreementDefs
import OrdersDescentChord

/-! Simultaneously select vertex shifts, a cube translation and a
common endpoint for each pair. The zero shift has priority, so the
final function remains unchanged on the whole anchor. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Start
open Finset Sharp Counting
open Cube (pr pr_mono pr_subtract pr_or_more pr_union_bound bad shiftCost len)
open scoped Classical BigOperators
set_option autoImplicit false
variable {k : ℕ} {H : Type} [AddCommGroup H] [Fintype H]

lemma words (k : ℕ) : size (Word k) = 2^k := by
  simp [size,Word,Fintype.card_finset]

lemma uniform (w : Word k) (P : H → Prop) :
    pr (fun z : Params k H => P (slot w z)) = pr P :=
  Chord.pullback (slot_uniform w) P

def compatible (E : H → H → Prop) (q : H → ℝ) (V : H → Prop) (τ : ℝ)
    (s : H → H) (z c : Params k H) :=
  exactCube V q (z+c) ∧ ∀ w, ¬ bad E τ (slot w z + s (slot w z)) (slot w (z+c))

def linked (E : H → H → Prop) (s : H → H) (t : Params k H → Params k H)
    (w : Word k) (z : Params k H) (u : H) :=
  common E (slot w z + s (slot w z)) (slot w (z+t z)) (slot w z+u)

def joined (E : H → H → Prop) (q : H → ℝ) (V : H → Prop)
    (s : H → H) (t : Params k H → Params k H) (Y : Word k → Finset H) (z : Params k H) :=
  exactCube V q (z+t z) ∧ ∀ w, ∃ u ∈ Y w, linked E s t w z u

variable (E : H → H → Prop) (q : H → ℝ) (V : H → Prop) {τ θ δ ε : ℝ}

lemma translations (s : H → H) (z : Params k H)
    (hV : ∀ x, V x → pr (fun y => V y ∧ bad E τ x y) ≤ θ)
    (hs : inside (fun x => V (x+s x)) z)
    (hd : δ ≤ pr (exactCube (d:=k) V q)) :
    δ-2^k*θ ≤ pr (compatible E q V τ s z) := by
  apply pr_subtract (P := fun c => exactCube V q (z+c)) (Q := fun c =>
    ∀ w, ¬ bad E τ (slot w z + s (slot w z)) (slot w (z+c)))
  · rw [Cube.pr_add]
    exact hd
  let F := fun w (c : Params k H) => V (slot w (z+c)) ∧
    bad E τ (slot w z + s (slot w z)) (slot w (z+c))
  have ha (w : Word k) : pr (F w) ≤ θ := by
    let P := fun y => V y ∧ bad E τ (slot w z + s (slot w z)) y
    change pr (fun c => P (slot w (z+c))) ≤ _
    rw [Cube.pr_add (fun c => P (slot w c)),uniform]
    exact hV _ (hs w)
  have hb := pr_union_bound ha
  rw [words] at hb
  refine le_trans (pr_mono ?_) hb
  intro c hc
  have he := hc.2
  simp only [not_forall,not_not] at he
  obtain ⟨w,hw⟩ := he
  exact ⟨w,hc.1.1 w,hw⟩

lemma endpoints (s : H → H) (t : Params k H → Params k H) (he : 0 < ε) (ht : 0 < τ)
    {D : ℝ} (hU : pr (fun z => ¬ compatible E q V τ s z (t z)) ≤ D) :
    ∃ Y : Word k → Finset H, (∀ w, len (Y w) ≤ shiftCost τ ε) ∧
      pr (fun z => ¬ joined E q V s t Y z) ≤ D+2^k*ε := by
  let U := fun z => compatible E q V τ s z (t z)
  have hh (w : Word k) (z : Params k H) (hz : U z) : τ ≤ pr (linked E s t w z) := by
    unfold linked
    rw [Cube.pr_add]
    exact (Cube.le_pr _ _).mpr (le_of_not_gt (hz.2 w))
  choose Y hY hy using fun w => Cube.pr_seeds U (linked E s t w) ε τ he ht (hh w)
  refine ⟨Y,fun w => (hY w).trans (by unfold shiftCost; linarith),pr_or_more hU ?_⟩
  have hi := pr_union_bound hy
  rw [words] at hi
  refine le_trans (pr_mono ?_) hi
  intro z hz
  by_contra hv
  apply hz.2
  refine ⟨hz.1.1,fun w => ?_⟩
  by_contra hx
  exact hv ⟨w,hz.1,fun y hy hh => hx ⟨y,hy,hh⟩⟩

theorem connect (he : 0 < ε) (ht : 0 < τ) (htd : τ ≤ δ)
    (hV : ∀ x, V x → pr (fun y => V y ∧ bad E τ x y) ≤ θ)
    (hθ : τ ≤ δ-2^k*θ) (hd : δ ≤ pr (exactCube (d:=k) V q)) :
    ∃ (B : Finset H) (T : Finset (Params k H)) (Y : Word k → Finset H)
      (s : H → H) (t : Params k H → Params k H),
      len B ≤ shiftCost τ ε ∧ len T ≤ shiftCost τ ε ∧
      (∀ w, len (Y w) ≤ shiftCost τ ε) ∧ (∀ x, s x ∈ B) ∧ (∀ x, V x → s x = 0) ∧
      (∀ z, t z ∈ T) ∧ pr (fun z => ¬ joined E q V s t Y z) ≤ (2^k*ε+ε)+2^k*ε := by
  have hv : τ ≤ pr V := by
    rw [← uniform (∅ : Word k)]
    exact htd.trans (hd.trans (pr_mono fun _ h => h.1 ∅))
  obtain ⟨B,s,hB,hs,h0,hF⟩ := Cube.shift_set V ε τ he ht hv
  let P := inside (d:=k) (fun x => V (x+s x))
  have hp : pr (fun z => ¬ P z) ≤ 2^k*ε := by
    rw [← words]
    exact Cube.all_but (R := fun w z => V (slot w z + s (slot w z)))
      (fun w => (uniform w (fun x => ¬V (x+s x))).le.trans hF)
  have hu (z : Params k H) (hz : P z) : τ ≤ pr (compatible E q V τ s z) :=
    hθ.trans (translations E q V s z hV hz hd)
  obtain ⟨T,t,hT,ht',_,hc⟩ := Cube.with_default P (compatible E q V τ s) ε τ he ht hu
  obtain ⟨Y,hY,hy⟩ := endpoints E q V s t he ht (pr_or_more hp hc)
  exact ⟨B,T,Y,s,t,hB,hT,hY,hs,h0,ht',hy⟩

#print axioms connect
end Cyclic.Orders.Agreement.Start
end
