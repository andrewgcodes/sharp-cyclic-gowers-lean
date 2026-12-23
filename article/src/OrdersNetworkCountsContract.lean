import OrdersNetworkCountsDirections

/-! Project a cube test onto the original coordinates. To check its
commutator equations on a monomial, split the monomial between two
faces of the cube of the corresponding weights. -/

noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Sampling MeasureTheory Finset
open Sharp.Vertical (pairing)
open Sharp (Z)
open scoped Classical
set_option autoImplicit false
variable {d k p arity : ℕ} {G : Model d}

namespace Lines

variable (L : Test (cubeModel G arity))

def component (i : Fin d) : (Vertex arity → ℝ) →ₗ[ℝ] ℝ :=
  ∑ t : Terms arity (G.w i), (L.l (key G arity i t):ℝ) • Sampling.coeff t.val

lemma component_apply (i : Fin d) (f : Vertex arity → ℝ) :
    component L i f =
      ∑ t : Terms arity (G.w i), (L.l (key G arity i t):ℝ) * Sampling.coeff t.val f := by
  simp only [component,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

lemma component_mono (i : Fin d) (s : Terms arity (G.w i)) :
    component L i (Coord.mono s.val) = (L.l (key G arity i s) : ℝ) := by
  rw [component_apply]
  have he (t : Terms arity (G.w i)) : Sampling.coeff t.val (Coord.mono s.val) =
      if t = s then 1 else 0 := by
    simpa only [one_mul,← Subtype.ext_iff] using coeff_mono t.val s.val 1
  simp [he,mul_ite]

lemma component_weight {i : Fin d} (hi : G.w i ≠ L.k) (f : Vertex arity → ℝ) :
    component L i f = 0 := by
  rw [component_apply]
  apply sum_eq_zero
  intro t _
  have hw : (cubeModel G arity).w (key G arity i t) ≠ L.k := (wt_key G arity i t).trans_ne hi
  rw [L.support _ hw,Int.cast_zero,zero_mul]

lemma component_detects : ∃ i : Fin d, ∃ v : Param arity ℤ, component L i (real v ^ L.k) ≠ 0 := by
  by_contra! h
  apply L.ne
  funext j
  revert j
  apply all_keys
  intro i t
  change L.l (key G arity i t) = 0
  by_cases hi : G.w i = L.k
  · have hs := detects (component L i) (h i) t.val (t.property.trans_eq hi)
    rw [component_mono] at hs
    exact Int.cast_eq_zero.mp hs
  · exact L.support _ ((wt_key G arity i t).trans_ne hi)

lemma sum_keys (f : Fin (dim G arity) → ℝ) : (∑ j, f j) =
    ∑ i, ∑ t : Terms arity (G.w i), f (key G arity i t) := by
  rw [← (order G arity).symm.sum_comp f]
  exact Fintype.sum_sigma _

lemma component_decode (x : Vec (dim G arity)) : pairing L.l x =
    ∑ i, component L i (fun w => decode G arity x w i) := by
  change (∑ j, (L.l j:ℝ)*x j) = _
  rw [sum_keys (G := G)]
  simp only [component_apply,decode_coeff]

lemma component_kills (i j : Fin d) (hij : G.w i + G.w j = L.k)
    {f : Vertex arity → ℝ} (hf : BoolPoly L.k f) :
    ∑ l, component L l f * G.comm (axis i 1) (axis j 1) l = 0 := by
  generalize hk : L.k = k at hf hij
  induction hf with
  | term w hw r =>
    obtain ⟨s,t,rfl⟩ := split_word w (hw.trans_eq hij.symm)
    have h := L.kills (key G arity i s) (key G arity j t) (by
      change wt G arity _ + wt G arity _ = _
      rw [wt_key,wt_key,hij,hk])
    rw [component_decode] at h
    simp_rw [comm_axis] at h
    have he (a : ℝ) : (fun v => a * Coord.mono (s.val ∪ t.val) v) =
        a • Coord.mono (s.val ∪ t.val) := rfl
    simp only [he,map_smul,smul_eq_mul] at h ⊢
    calc
      _ = r * ∑ l, G.comm (axis i 1) (axis j 1) l *
          component L l (Coord.mono (s.val ∪ t.val)) := by
        rw [Finset.mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [h,mul_zero]
  | @add f g _ _ ih ig =>
    change ∑ l, component L l (f+g) * _ = _
    simp only [map_add,add_mul,sum_add_distrib,ih,ig,add_zero]

#print axioms component_detects
#print axioms component_kills
end Lines
end Cyclic.Orders.Nil.Balance
end
