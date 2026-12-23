import SharpDenomGaugeDifference
import SharpDescentCube

/-! A difference of a Boolean cubic along the new first axis has
degree at most two. This gives the degree drop for the gauge over
arbitrary-dimensional affine cubes, with integer frequency variables. -/

noncomputable section
namespace Cyclic.Sharp.Vertical
open Coord
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} (G : Model d)
variable (χ : Z (count G 3))
variable (U : Split (M G χ))
open scoped Matrix


open Finset

variable {m k : ℕ}

theorem zero_not_face (u : Vertex m) : 0 ∉ u.map (Fin.succEmb m) := by
  intro h
  obtain ⟨i,_,he⟩ := mem_map.mp h
  exact Fin.succ_ne_zero i he

theorem drop_axis (s : Vertex (m+1)) :
    ∃ t : Vertex m, t.map (Fin.succEmb m) = s.erase 0 := by
  let f := Fin.succEmb m
  refine ⟨s.preimage f f.injective.injOn,?_⟩
  ext i
  rw [mem_map,mem_erase]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨Fin.succ_ne_zero j,mem_preimage.mp hj⟩
  · rintro ⟨hi,hs⟩
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
    exact ⟨j,mem_preimage.mpr hs,rfl⟩

theorem bool_difference {f : Vertex (m+1) → ℝ} (hf : BoolPoly (k+1) f) :
    BoolPoly k (fun u : Vertex m =>
      f (insert 0 (u.map (Fin.succEmb m))) - f (u.map (Fin.succEmb m))) := by
  induction hf with
  | term s hs r =>
    by_cases h : 0 ∈ s
    · obtain ⟨t,ht⟩ := drop_axis s
      have ht' : t.card ≤ k := by
        have hc := card_erase_add_one h
        rw [← ht,card_map] at hc
        omega
      convert BoolPoly.term t ht' r using 1
      funext u
      have hn : ¬s ⊆ u.map (Fin.succEmb m) := fun he => zero_not_face u (he h)
      simp only [Coord.mono,if_neg hn,mul_zero,sub_zero,subset_insert_iff,← ht,map_subset_map]
    · simp only [Coord.mono,subset_insert_iff_of_notMem h,sub_self]
      exact BoolPoly.const _
  | add _ _ ih ig =>
    convert ih.add ig using 1
    funext u
    dsimp only
    ring

theorem affine_difference {X : Type} [AddCommGroup X] (f : X → ℝ)
    (x z : X) (h : Fin m → X)
    (hf : BoolPoly (k+1) (fun u => f (Coord.affine x (Fin.cons z h) u))) :
    BoolPoly k (fun u => f (Coord.affine x h u + z) - f (Coord.affine x h u)) := by
  convert bool_difference hf using 1
  funext u
  simp only [Coord.affine,sum_insert (zero_not_face u),sum_map,Fin.coe_succEmb,
    Fin.cons_succ,Fin.cons_zero]
  rw [add_comm z,add_assoc]

theorem cover_linear {X : Type} [AddCommGroup X] (f : X →+ ℝ)
    (x : X) (h : Fin m → X) : BoolPoly 1 (fun v => f (Coord.affine x h v)) := by
  simpa only [Coord.affine,Gowers.vertex,map_add,map_sum] using!
    Lower.real_vertex (fun j => f (h j)) (f x)

theorem cover_horizontal (L : Horiz G →ₗ[ℝ] Horiz G)
    (x : Cover G) (h : Fin m → Cover G) (i : Fin (count G 1)) :
    BoolPoly 1 (fun v => L (Coord.affine x h v).1 i) := by
  simpa only [Coord.affine,Gowers.vertex,Prod.fst_add,Prod.fst_sum,map_add,map_sum,
    Pi.add_apply,Finset.sum_apply] using! Lower.real_vertex (fun j => L (h j).1 i) (L x.1 i)

theorem cover_label (x : Cover G) (h : Fin m → Cover G) (i : Fin (count G 2)) :
    BoolPoly 1 (fun v => ((Coord.affine x h v).2 i : ℝ)) := by
  simpa only [Coord.affine,Prod.snd_add,Prod.snd_sum,Pi.add_apply,Finset.sum_apply]
    using BoolPoly.affine_poly (x.2 i) (fun j => (h j).2 i)

theorem C_bool {u v : Vertex m → Horiz G}
    (hu : ∀ i, BoolPoly 1 (fun w => u w i)) (hv : ∀ i, BoolPoly 1 (fun w => v w i))
    (i : Fin (count G 2)) : BoolPoly 2 (fun w => C G (u w) (v w) i) := by
  have h := cross_bool (w₂_cross G i) hu hv
  simpa only [w₂,Pi.neg_apply,neg_one_mul,neg_neg] using h.scale (-1)

theorem Γ_degree (x : Cover G) (h : Fin m → Cover G) :
    BoolPoly 3 (fun v => Γ G χ U (Coord.affine x h v)) := by
  let u := fun v => actPart G χ U (Coord.affine x h v).1
  let t := fun v => passPart G χ U (Coord.affine x h v).1
  let l := fun v => (Coord.affine x h v).2
  have hu (i) : BoolPoly 1 (fun v => u v i) := cover_horizontal G _ x h i
  have ht (i) : BoolPoly 1 (fun v => t v i) := cover_horizontal G _ x h i
  have hl (i) : BoolPoly 1 (fun v => (l v i:ℝ)) := cover_label G x h i
  have h₁ : BoolPoly 3 (fun v => pairing (l v) (C G (u v) (t v))) :=
    (BoolPoly.grading m).sum (s := univ) (f := fun i v => (l v i:ℝ)*C G (u v) (t v) i)
      (fun i _ => (hl i).mul (C_bool G hu ht i))
  have h₂ : BoolPoly 3 (fun v => pairing (l v) (C G (t v) (t v))) :=
    (BoolPoly.grading m).sum (s := univ) (f := fun i v => (l v i:ℝ)*C G (t v) (t v) i)
      (fun i _ => (hl i).mul (C_bool G ht ht i))
  have h₃ := cross_bool (H_cross G χ) hu ht
  have h₄ := q_degree_of G χ ht
  have hh := ((h₁.add h₃).add h₄).add (h₂.scale (2:ℝ)⁻¹)
  simpa only [Γ,straightPhase,div_eq_inv_mul,u,t,l] using hh

theorem gaugePhase_degree (n : Period G) (x : Cover G) (h : Fin m → Cover G) :
    BoolPoly 2 (fun v => gaugePhase G χ U n (Coord.affine x h v)) := by
  have hΓ := affine_difference (Γ G χ U) x (shiftVector G χ n) h
    (k := 2) (Γ_degree G χ U x _)
  simpa only [gaugePhase,← add_sub_assoc] using (modePhase_degree G χ n x h).add hΓ

#print axioms Γ_degree
#print axioms gaugePhase_degree

def passiveLinear (l₀ : MidFreq G) (n : Horiz G) : Cover G →+ ℝ :=
  AddMonoidHom.mk' (fun x => pairing x.2 (C G n n)/2 -
    (pairing l₀ (B G (passPart G χ U x.1) n) + evenA G χ (passPart G χ U x.1) n)/2)
    (by
      intro x y
      simp only [Prod.snd_add,Prod.fst_add,map_add,LinearMap.add_apply,pairing_add,B_add_left]
      ring)

theorem passive_affine (l₀ : MidFreq G) {n : Horiz G} (hn : n ∈ kernel G χ) (x : Cover G) :
    passivePhase G χ U l₀ n x = q G χ n + passiveLinear G χ U l₀ n x := by
  change _ = _ + (pairing x.2 (C G n n)/2 -
    (pairing l₀ (B G (passPart G χ U x.1) n) + evenA G χ (passPart G χ U x.1) n)/2)
  rw [evenA_eq G χ (pass_mem G χ U _) hn,← add_sub_assoc]
  rfl

theorem passivePhase_degree (l₀ : MidFreq G) {n : Horiz G} (hn : n ∈ kernel G χ)
    (x : Cover G) (h : Fin m → Cover G) :
    BoolPoly 1 (fun v => passivePhase G χ U l₀ n (Coord.affine x h v)) := by
  simp only [passive_affine G χ U l₀ hn]
  exact (BoolPoly.const _).add (cover_linear _ _ _)

theorem radical_affine {W : Submodule ℚ (LabelQ G)} {T : Submodule ℝ (Horiz G)}
    (hT : Radical G χ W T) {n : Period G} (hn : realZ n ∈ T) (l₀ : MidFreq G) :
    ∃ L : Cover G →+ ℝ, ∀ x, coset G W l₀ x.2 →
      gaugePhase G χ U n x = q G χ (realZ n) + L x := by
  refine ⟨passiveLinear G χ U l₀ (realZ n),fun x hx => ?_⟩
  rw [gaugePhase_radical G χ U hT hn hx,passive_affine G χ U l₀ (hT.passive hn)]

theorem Γ_cancel (x : Cover G) (h : Fin 4 → Cover G) :
    ∏ w : Vertex 4, Gowers.twist w.card (Gowers.e (Γ G χ U (Coord.affine x h w))) = 1 :=
  Lower.cubic_cancel (Γ_degree G χ U x h)

theorem gauged_cube (f : G.Space → ℂ) (x : Cover G) (h : Fin 4 → Cover G) :
    Gowers.cube (Reflect.same (gauged G f χ U)) h x =
      Gowers.cube (Reflect.same (rawMode G f χ)) h x := by
  simp only [Gowers.cube,Reflect.same,gauged,Gowers.twist_mul,prod_mul_distrib]
  have he : ∏ w : Vertex 4, Gowers.twist w.card
      (Gowers.e (Γ G χ U (Gowers.vertex h x w))) = 1 := Γ_cancel G χ U x h
  rw [he,one_mul]

#print axioms radical_affine
#print axioms passivePhase_degree
#print axioms gauged_cube
end Cyclic.Sharp.Vertical
end
