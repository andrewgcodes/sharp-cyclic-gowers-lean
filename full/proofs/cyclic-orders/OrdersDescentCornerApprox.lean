import OrdersDescentUnique
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! The algebra of products of continuous single-vertex observables on
the nonbase vertices separates points of the compact cube set. -/
noncomputable section
namespace Cyclic.Orders.Nil.Corner
open Finset
open scoped Classical ComplexConjugate
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

abbrev rest : Finset (Vertex (G.step+1)) := univ.erase ∅

def word (F : Vertex (G.step+1) → C(G.Space,ℂ)) (q : G.cubes (G.step+1)) : ℂ :=
  ∏ v ∈ rest G, F v (q.val v)

inductive Products : (G.cubes (G.step+1) → ℂ) → Prop
  | term (c : ℂ) (F : Vertex (G.step+1) → C(G.Space,ℂ)) : Products (fun q => c * word G F q)
  | add {f g} (hf : Products f) (hg : Products g) : Products (fun q => f q + g q)

namespace Products
variable {G} {f g : G.cubes (G.step+1) → ℂ}

lemma const (c : ℂ) : Products G (fun _ => c) := by
  simpa only [word, ContinuousMap.one_apply, prod_const_one, mul_one] using
    Products.term (G := G) c (fun _ => 1)

lemma mul_term (hf : Products G f) (c : ℂ) (F : Vertex (G.step+1) → C(G.Space,ℂ)) :
    Products G (fun q => f q * (c * word G F q)) := by
  induction hf with
  | term b H =>
    have h := Products.term (G := G) (b*c) (fun i => H i * F i)
    simp only [word,ContinuousMap.mul_apply,prod_mul_distrib,mul_mul_mul_comm b c] at h
    exact h
  | add _ _ ih ig => simp only [add_mul]; exact ih.add ig

lemma mul (hf : Products G f) (hg : Products G g) : Products G (fun q => f q * g q) := by
  induction hg with
  | term c F => exact hf.mul_term c F
  | add _ _ ih ig => simp only [mul_add]; exact ih.add ig

lemma conjugate (hf : Products G f) : Products G (fun q => conj (f q)) := by
  induction hf with
  | term c F =>
    simpa only [word,ContinuousMap.star_apply,Complex.star_def,map_mul,map_prod] using
      Products.term (G := G) (conj c) (fun i => star (F i))
  | add _ _ ih ig => simp only [map_add]; exact ih.add ig

lemma single (v : Vertex (G.step+1)) (hv : v ≠ ∅) (u : C(G.Space,ℂ)) :
    Products G (fun q => u (q.val v)) := by
  let F := fun w : Vertex (G.step+1) => if w = v then u else 1
  have he (q) : word G F q = u (q.val v) := by
    rw [word,prod_eq_single_of_mem v (mem_erase.mpr ⟨hv,mem_univ _⟩)]
    · simp [F]
    · intro w _ hne
      simp [F,hne]
  simpa only [he,one_mul] using Products.term (G := G) 1 F

end Products

def algebra : StarSubalgebra ℂ C(G.cubes (G.step+1),ℂ) where
  carrier := {f | Products G f}
  mul_mem' := fun hf hg => Products.mul hf hg
  add_mem' := fun hf hg => Products.add hf hg
  algebraMap_mem' := fun c => Products.const c
  star_mem' := fun hf => Products.conjugate hf

def observe (v : Vertex (G.step+1)) : C(G.cubes (G.step+1), G.Space) :=
  ⟨fun q => q.val v, (continuous_apply v).comp continuous_subtype_val⟩

theorem separates : (algebra G).SeparatesPoints := by
  intro x y hxy
  have h : ∃ v, v ≠ ∅ ∧ x.val v ≠ y.val v := by
    by_contra! he
    exact hxy (unique G (fun v hv => he v (Finset.nonempty_iff_ne_empty.mpr hv)))
  obtain ⟨v,hv,he⟩ := h
  let u : C(G.Space,ℂ) := ⟨fun a => (dist a (x.val v) : ℂ),
    Complex.continuous_ofReal.comp (continuous_id.dist continuous_const)⟩
  refine ⟨_,⟨u.comp (observe G v),Products.single v hv u,rfl⟩,?_⟩
  change (dist (x.val v) (x.val v) : ℂ) ≠ (dist (y.val v) (x.val v) : ℂ)
  rw [dist_self,Complex.ofReal_zero,ne_comm,Complex.ofReal_ne_zero]
  exact dist_ne_zero.mpr (Ne.symm he)

theorem approximation (Ψ : C(G.Space,ℂ)) (ε : ℝ) (he : 0 < ε) :
    ∃ f : G.cubes (G.step+1) → ℂ, Products G f ∧
      ∀ q : G.cubes (G.step+1), ‖conj (Ψ (q.val ∅)) - f q‖ ≤ ε := by
  have : CompactSpace (G.cubes (G.step+1)) := isCompact_iff_compactSpace.mp (G.compact_cubes (G.step+1))
  let u := star (Ψ.comp (observe G ∅))
  have h : u ∈ closure ((algebra G) : Set C(G.cubes (G.step+1),ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe,
      ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ (separates G)]
    exact Set.mem_univ u
  obtain ⟨v,hv,hu⟩ := Metric.mem_closure_iff.mp h ε he
  refine ⟨v,hv,fun q => ?_⟩
  have hq := (ContinuousMap.dist_apply_le_dist q).trans hu.le
  rw [dist_eq_norm_sub] at hq
  exact hq

#print axioms separates
#print axioms approximation
end Cyclic.Orders.Nil.Corner
end
