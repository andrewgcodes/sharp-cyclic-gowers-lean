import OrdersNetworkPairSplit
import OrdersGowersHaar
import Mathlib.MeasureTheory.Integral.Average

/-! The horizontal disintegration as an identity of mixed integrals.
A single displacement witnesses the full absolute value before applying
the cube Cauchy–Schwarz inequality at the marked vertex. -/

noncomputable section
namespace Cyclic.Orders.Nil.Pair
open Finset MeasureTheory
open scoped Classical
set_option autoImplicit false
variable {d k a : ℕ} (G : Model d)
open Model
open scoped ComplexConjugate

def paired (F : Vertex (k+1) → G.Space → ℂ) (a : A G)
    (w : Vertex k) (z : (H G).Space) : ℂ :=
  F (lower 0 w) (fst G z) * conj (F (upper 0 w) (G.leftAction (shift G a) (snd G z)))

lemma product_mix (F : Vertex (k+1) → G.Space → ℂ) (a : A G) (q : Vertex k → (H G).Space) :
    G.productAt F (mix G a q) = (H G).productAt (paired G F a) q := by
  rw [G.productAt_split 0]
  simp only [productAt,paired,side₀,side₁,Function.comp_apply,mix_lower,mix_upper,
    Gowers.twist_mul,Gowers.twist_conj,prod_mul_distrib,map_prod]

theorem mixed_integral {F : Vertex (k+1) → G.Space → ℂ} (hm : ∀ w, Measurable (F w))
    (hb : ∀ w, ∃ C : ℝ, ∀ x, ‖F w x‖ ≤ C) :
    Integrable (fun a => (H G).mixed k (paired G F a)) (law G) ∧
    G.mixed (k+1) F = ∫ a, (H G).mixed k (paired G F a) ∂law G := by
  let T := Function.uncurry (mix G (k := k))
  have hp := split_cubes G k
  have h := hp.integrable_comp_of_integrable
    ((G.productAt_memLp hm hb).integrable (by norm_num))
  have he : G.productAt F ∘ T =
      Function.uncurry (fun a => (H G).productAt (paired G F a)) :=
    funext fun z => product_mix G F z.1 z.2
  change Integrable (G.productAt F ∘ T) _ at h
  rw [he] at h
  refine ⟨h.integral_prod_left,?_⟩
  rw [mixed,← hp.map_eq,integral_map hp.measurable.aemeasurable
    (G.productAt_measurable hm).aestronglyMeasurable]
  change (∫ z, (G.productAt F ∘ T) z ∂(law G).prod ((H G).haarCubes k)) = _
  rw [he]
  exact integral_prod _ h

theorem at_lower {F : Vertex (k+1) → G.Space → ℂ} (hm : ∀ w, Measurable (F w))
    (hb : ∀ w x, ‖F w x‖ ≤ 1) (w : Vertex k) :
    ∃ a : Vec d, ‖G.mixed (k+1) F‖^(2^k) ≤
      ‖(H G).meanCube k (fun z => F (lower 0 w) (fst G z) *
        conj (F (upper 0 w) (G.leftAction a (snd G z))))‖ := by
  obtain ⟨hi,he⟩ := mixed_integral G hm (fun u => ⟨1,hb u⟩)
  obtain ⟨t,ht⟩ := exists_integral_le hi.norm
  have h₁ : ‖G.mixed (k+1) F‖ ≤ ‖(H G).mixed k (paired G F t)‖ := by
    rw [he]
    exact (norm_integral_le_integral_norm _).trans ht
  refine ⟨shift G t,(pow_le_pow_left₀ (norm_nonneg _) h₁ _).trans
    ((H G).mixed_at w (F := paired G F t) ?_ ?_)⟩
  · intro v
    exact ((hm _).comp (fst_continuous G).measurable).mul
      (Complex.continuous_conj.measurable.comp ((hm _).comp
        (((G.continuous_leftAction _).comp (snd_continuous G)).measurable)))
  intro v z
  rw [paired,norm_mul,Complex.norm_conj]
  exact mul_le_one₀ (hb _ _) (norm_nonneg _) (hb _ _)

theorem marked (k : ℕ) (F D : G.Readout) (hf : ∀ x, ‖F x‖ ≤ 1) (hd : ∀ x, ‖D x‖ ≤ 1) :
    ∃ a : Vec d, ‖G.mixed (k+1) (fun w => if w = ∅ then ⇑D else ⇑F)‖^(2^k) ≤
      ‖(H G).meanCube k (fun z => D (fst G z) * conj (F (G.leftAction a (snd G z))))‖ := by
  let Φ := fun w : Vertex (k+1) => if w = ∅ then ⇑D else ⇑F
  have hm (w) : Measurable (Φ w) := by
    unfold Φ
    split
    · exact D.continuous.measurable
    exact F.continuous.measurable
  have hb (w) : ∀ x, ‖Φ w x‖ ≤ 1 := by
    unfold Φ
    split
    · exact hd
    exact hf
  have hl : lower (0 : Fin (k+1)) ∅ = ∅ := by simp [lower]
  have hu : upper (0 : Fin (k+1)) ∅ ≠ ∅ := by simp [upper]
  simpa only [Φ,hl,if_pos rfl,if_neg hu] using at_lower G hm hb ∅

#print axioms mixed_integral
#print axioms marked
end Cyclic.Orders.Nil.Pair
end
