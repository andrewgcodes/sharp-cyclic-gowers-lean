import OrdersDescentFaces
import Sampling

/-! Uniformity of the chord and the loss from covering derivative bases. -/

noncomputable section
namespace Cyclic.Orders
open Finset CyclicSampling
open scoped Classical BigOperators
set_option autoImplicit false

variable {d k : ℕ} {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]

namespace Chord

theorem map_unif {G : Type} [AddCommGroup G] [Fintype G] (f : G → H)
    (hadd : ∀ x y, f (x + y) = f x + f y) (hs : Function.Surjective f) :
    (Law.unif G).map f = Law.unif H := by
  refine Law.avg_ext fun g => ?_
  rw [Law.avg_map]
  simp only [Law.avg, Law.unif, ← mul_sum]
  have hG : (Fintype.card G : ℝ) ≠ 0 := by positivity
  have hH : (Fintype.card H : ℝ) ≠ 0 := by positivity
  rw [inv_mul_eq_div, inv_mul_eq_div, div_eq_div_iff hG hH, mul_comm, mul_comm _ (Fintype.card G : ℝ)]
  exact CyclicSampling.uniform f hadd hs g

theorem pullback {G : Type} [Fintype G] [Nonempty G] {f : G → H}
    (hf : (Law.unif G).map f = Law.unif H) (P : H → Prop) :
    Cube.pr (fun x => P (f x)) = Cube.pr P := by
  unfold Cube.pr Law.probability
  rw [← hf, Law.avg_map]

omit [Fintype H] in
theorem slot_add (w : Word d) (x y : Params d H) :
    slot w (x + y) = slot w x + slot w y := by
  simp only [slot, Gowers.vertex, Prod.fst_add, Prod.snd_add, Pi.add_apply, sum_add_distrib]
  abel

omit [Fintype H] in
theorem gap_add (w v : Word d) (x y : Params d H) :
    slot v (x + y) - slot w (x + y) = (slot v x - slot w x) + (slot v y - slot w y) := by
  rw [slot_add, slot_add, sub_add_sub_comm]

omit [Fintype H] in
theorem gap_eq (w v : Word d) (x : Params d H) :
    slot v x - slot w x = sample v x.1 - sample w x.1 :=
  add_sub_add_left_eq_sub _ _ _

omit [Fintype H] in
/-- Adjusting one pivot leaves all common positions untouched. -/
theorem adjust {w v : Word d} (ha : apart w v) (g : Fin d → H) (u : H) :
    ∃ h : Fin d → H, sample v h - sample w h = u ∧ ∀ j, (j ∈ w ↔ j ∈ v) → h j = g j := by
  have hp : 0 < ((w \ v) ∪ (v \ w)).card := by
    have he := ha.1
    omega
  obtain ⟨p, hp⟩ := card_pos.mp hp
  simp only [mem_union, mem_sdiff] at hp
  let a := u - (sample v g - sample w g)
  refine ⟨g + pulse p (if p ∈ v then a else -a), ?_, ?_⟩
  · rw [sample_add, sample_add, sample_pulse, sample_pulse]
    rcases hp with ⟨hw, hv⟩ | ⟨hv, hw⟩ <;> simp only [hw, hv, if_true, if_false, a] <;> abel
  · intro j hj
    have hn : p ≠ j := by rintro rfl; tauto
    simp [pulse, hn]

omit [Fintype H] in
theorem extract_add (e : Fin k ↪ Fin d) (w : Word d) (x y : Params d H) :
    extract e w (x+y) = extract e w x + extract e w y := by
  refine Prod.ext (funext fun i => ?_) (slot_add w x y)
  by_cases h : e i ∈ w <;> simp [extract, step, h, add_comm]

theorem uniform_derivative {w v : Word d} (ha : apart w v) {e : Fin k ↪ Fin d}
    (he : Common e w v) :
    (Law.unif (Params d H)).map (fun x => (slot v x - slot w x, extract e w x)) =
      Law.unif (H × Params k H) := by
  refine map_unif _ (fun x y => Prod.ext (gap_add w v x y) (extract_add e w x y)) ?_
  rintro ⟨u, s, b⟩
  let g := Function.extend e (fun i => step w (e i) (s i)) (fun _ => 0)
  obtain ⟨h, hu, hj⟩ := adjust ha g u
  refine ⟨(h, b - sample w h), Prod.ext ((gap_eq w v _).trans hu) (Prod.ext ?_ ?_)⟩
  · funext i
    change step w (e i) (h (e i)) = s i
    rw [hj _ (he i), show g (e i) = _ from e.injective.extend_apply _ _ i]
    by_cases hw : e i ∈ w <;> simp [step, hw]
  · exact sub_add_cancel _ _

end Chord

open Chord

theorem slot_uniform (w : Word d) :
    (Law.unif (Params d H)).map (slot w) = Law.unif H := by
  refine map_unif _ (slot_add w) (fun b => ⟨(0,b), ?_⟩)
  simp [slot, Gowers.vertex]

theorem chord_uniform (w v : Word d) (ha : apart w v) :
    (Law.unif (Params d H)).map (fun x => (slot w x, slot v x - slot w x)) =
      Law.unif (H × H) := by
  refine map_unif _ (fun x y => Prod.ext (slot_add w x y) (gap_add w v x y)) ?_
  rintro ⟨b, u⟩
  obtain ⟨h, hu, _⟩ := adjust ha 0 u
  exact ⟨(h, b - sample w h), Prod.ext (sub_add_cancel _ _) ((gap_eq w v _).trans hu)⟩

theorem chord_loss {d k : ℕ} (hd : 6*(k+1)+10 ≤ d+1) (w v : Word d) (ha : apart w v)
    {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] (A : H → Prop) (q : H → V) (B : H → H → Prop) {δ : ℝ}
    (hl : ∀ u, Cube.pr (fun z : Params k H =>
      exactCube (fun y => A y ∧ A (y+u)) (fun y => q (y+u) - q y) z ∧ ¬ B u z.2) ≤ δ) :
    Cube.pr (fun x : Params d H =>
      full (k+1) A q x ∧ ¬ B (slot v x - slot w x) (slot w x)) ≤ δ := by
  obtain ⟨e, he⟩ := choose_common hd ha
  let P := fun (u : H) (z : Params k H) =>
    exactCube (fun y => A y ∧ A (y+u)) (fun y => q (y+u) - q y) z ∧ ¬ B u z.2
  calc
    _ ≤ Cube.pr (fun x : Params d H => P (slot v x - slot w x) (extract e w x)) :=
      Cube.pr_mono fun _ hx => ⟨exact_derivative he hx.1, hx.2⟩
    _ = Cube.pr (fun t : H × Params k H => P t.1 t.2) :=
      pullback (uniform_derivative ha he) (fun t => P t.1 t.2)
    _ ≤ δ := by
      rw [Cube.pr_pair P]
      exact Law.avg_of_le _ (fun u _ => hl u)

#print axioms slot_uniform
#print axioms chord_uniform
#print axioms chord_loss
end Cyclic.Orders
end
