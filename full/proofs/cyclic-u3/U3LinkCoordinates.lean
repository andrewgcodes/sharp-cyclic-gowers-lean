import U3LinkPatch
import U3ShortCoordinates
import U3Denom

/-! Both applications of §3 take place on a finite plane. The input for
the frequency-set case is embedded in the horizontal axis. This avoids
simultaneous rectification or a uniform bound on an auxiliary index. -/
noncomputable section
namespace Cyclic.U3.Lifts
open Finset U3Network
open Cube (len len_mono len_pos len_nonneg)
open Predict (graph)
open scoped Classical Pointwise
set_option autoImplicit false

variable {p a c n : ℕ} [NeZero p]

omit [NeZero p] in
lemma graph_size {V : Type} [AddCommGroup V] [DecidableEq V]
    (A : Finset (ZMod p)) (ξ : ZMod p → V) : len (graph A ξ) = len A := by
  rw [graph,len,len,card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e)]

lemma graph_reduction (A : Finset (ZMod p)) (ξ : ZMod p → ZMod p) :
    len (graph A ξ + graph A ξ) ≤
      len (graph A (fun x => ((ξ x).val:ℤ)) + graph A (fun x => ((ξ x).val:ℤ))) := by
  unfold graph
  apply sum_images
  intro x _ y _ u _ v _ e
  apply Prod.ext
  · exact (congrArg Prod.fst e : x + y = _ + _)
  have h := congrArg (fun w : ZMod p × ℤ => (w.2 : ZMod p)) e
  simpa only [Prod.snd_add,Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val] using h

omit [NeZero p] in
lemma graph_zero (S : Finset (ZMod p)) :
    len (graph S (fun _ => (0:ZMod p)) + graph S (fun _ => (0:ZMod p))) ≤ len (S+S) := by
  have h := sum_images S id (fun x => (x,(0:ZMod p)))
    (by intro x _ y _ u _ v _ e; exact Prod.ext e rfl)
  rw [image_id] at h
  exact h

omit [NeZero p] in
lemma first_inj {A : Finset (ZMod p)} {ξ : ZMod p → ZMod p} {T : Finset (Plane p)}
    (h : T ⊆ graph A ξ) : Set.InjOn Prod.fst (T : Set (Plane p)) := by
  intro x hx y hy e
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (h hx)
  obtain ⟨y,hy,rfl⟩ := mem_image.mp (h hy)
  change x = y at e
  rw [e]

lemma power_up {u v : ℕ} (hu : u ≤ v) (h : ℕ) :
    (2:ℝ)^(u*h) ≤ 2^(v*h) := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right h hu)

theorem graph_stage : Denom.GraphStage := by
  intro a
  obtain ⟨c,hc⟩ := exists_patch a
  refine ⟨Short.cost (bound a c),fun _ => 0,?_⟩
  intro n p _ hn hp _ A ξ ha hd
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have hA : A.Nonempty := card_pos.mp (Nat.cast_pos.mp
    ((div_pos hp' (by positivity : 0 < (2:ℝ)^(a*n))).trans_le ha))
  have hδ := (graph_reduction A ξ).trans hd
  obtain ⟨P⟩ := hc hn (graph A ξ) (hA.image _) (by rw [graph_size]; exact hδ)
  let f := fun x => (x,ξ x)
  let D := A.filter (fun x => f x ∈ P.T)
  let u := fun x => lift P.Ω P.o (f x)
  obtain ⟨ht,he⟩ := len_pull A f (fun _ _ e => congrArg Prod.fst e) P.sub
  have hmass : len A / 2^(c*n) ≤ len D := by
    rw [show len D = len P.T from he]
    simpa only [graph_size] using P.mass
  have hmem (x) (hx : x ∈ D) : f x ∈ P.T := (mem_filter.mp hx).2
  refine Short.graph_coordinates (c := bound a c) hp hn A D ξ u (.inl false) (.inl true)
    P.lat (fun _ _ => rfl) (fun _ _ => rfl)
    (fun x hx y hy => P.lat_sub (hmem _ hx) (hmem _ hy))
    (fun x hx y hy => P.small _ (hmem _ hx) _ (hmem _ hy))
    (P.rank.trans (Nat.mul_le_mul_right _ (by unfold bound;omega))) ?_ ?_ (filter_subset _ _)
    (P.count_graph a hn (first_inj P.sub))
  · have hsum : len (graph D u + graph D u) ≤ len (graph A ξ + graph A ξ) := by
      apply le_trans _ (len_mono (add_subset_add P.sub P.sub))
      rw [← show D.image f = P.T from ht]
      apply sum_images
      intro x hx y hy z hz t ht' e
      apply Prod.ext
      · exact (congrArg Prod.fst e : x + y = _ + _)
      exact preserve P.small (hmem _ hx) (hmem _ hy) (hmem _ hz) (hmem _ ht') e
    apply (hsum.trans hδ).trans
    have he' := (div_le_iff₀' (by positivity)).mp hmass
    apply (mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ (2:ℝ)^(a*n))).trans
    rw [← mul_assoc,← pow_add,← Nat.add_mul]
    exact mul_le_mul_of_nonneg_right (power_up (by unfold bound;omega) _) (len_nonneg _)
  · apply le_trans _ ((div_le_div_of_nonneg_right ha (by positivity :
      0 ≤ (2:ℝ)^(c*n))).trans hmass)
    rw [div_div,← pow_add,← Nat.add_mul]
    exact div_le_div_of_nonneg_left hp'.le (by positivity) (power_up (by unfold bound;omega) _)

theorem frequency_stage : Denom.FrequencyStage := by
  intro a
  obtain ⟨c,hc⟩ := exists_patch a
  refine ⟨Short.cost (bound a c),fun _ => 0,?_⟩
  intro n p _ hn hp _ S hs hd hb
  let ξ := fun _ : ZMod p => (0:ZMod p)
  obtain ⟨P⟩ := hc hn (graph S ξ) (hs.image _) (by rw [graph_size]; exact (graph_zero S).trans hd)
  let f := fun x => (x,ξ x)
  let D := S.filter (fun x => f x ∈ P.T)
  let u := fun x => lift P.Ω P.o (f x)
  obtain ⟨_,he⟩ := len_pull S f (fun _ _ e => congrArg Prod.fst e) P.sub
  have hmem (x) (hx : x ∈ D) : f x ∈ P.T := (mem_filter.mp hx).2
  have hsize : len D = len P.T := he
  refine Short.frequency_coordinates (c := bound a c) hp hn S D u (.inl false)
    P.lat (fun _ _ => rfl) (fun x hx y hy => P.lat_sub (hmem _ hx) (hmem _ hy))
    (fun x hx y hy => P.small _ (hmem _ hx) _ (hmem _ hy))
    (P.rank.trans (Nat.mul_le_mul_right _ (by unfold bound;omega))) (filter_subset _ _)
    (card_pos.mp (Nat.cast_pos.mp ((len_pos P.nonempty).trans_eq hsize.symm))) ?_
    (P.count_freq hn (by rw [graph_size]; exact hb))
  rw [hsize,← graph_size S ξ]
  exact (div_le_div_of_nonneg_left (len_nonneg _) (by positivity)
    (power_up (by unfold bound;omega) _)).trans P.mass

#print axioms graph_stage
#print axioms frequency_stage
end Cyclic.U3.Lifts
