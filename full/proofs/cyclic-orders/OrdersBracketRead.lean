import OrdersBracketSpan

/-! The linear readout on all blocks, normalized by the length of the
tensor contributing to the terminal entry. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open Module Finset
open scoped Classical
set_option autoImplicit false
variable {d e s t B C : ℕ} {G : Model d} {H : Model e}
  {W V : Submodule ℚ (VecQ d)} {b : VecQ d →ₗ[ℚ] ℚ}

namespace Blocks
open Tensor
variable {k : ℕ}

section
variable {ι J : Type} [Fintype ι]
  (f : J → Shape k) (u : J → Factors d)

abbrev Full (f : J → Shape k) := ∀ j, Mat (f j).len

def generator (G : Model d) (x : Fin d) : Full f :=
  fun j => edge G (f j).len (u j) (f j).prof x

theorem prod_apply (G : Model d) (xs : List (Fin d)) (j : J) :
    (xs.map (generator f u G)).prod j =
    (xs.map (edge G (f j).len (u j) (f j).prof)).prod := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.prod_cons,Pi.mul_apply,ih,List.map_cons,List.prod_cons]
    rfl

def scan (r : ℕ) (key : Shape k → J) : Full f →ₗ[ℚ] ℚ :=
  ∑ s, (Shape.tip r (f (key s))).comp (LinearMap.proj (key s))

theorem scan_prod (G : Model d) (r : ℕ) (key : Shape k → J) (l : Factors d)
    (hf : ∀ s, f (key s) = s) (hu : ∀ s, u (key s) = l)
    (xs : List (Fin d)) (hx : xs ≠ []) :
    scan f r key (xs.map (generator f u G)).prod =
      if total G xs ≤ k then coeff r l (xs.map letter) else 0 := by
  rw [← Shape.tip_sum _ _ _ _ _ hx,scan,LinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [LinearMap.comp_apply,LinearMap.proj_apply,prod_apply,hu,hf]

def decode (r : ι → ℕ) (v : ι → VecQ d) (key : ι → Shape k → J) :
    Full f →ₗ[ℚ] VecQ d :=
  ∑ i, (scan f (r i) (key i)).smulRight ((r i : ℚ)⁻¹ • v i)

theorem decode_prod (G : Model d) (hk : k = G.step)
    (r : ι → ℕ) (v : ι → VecQ d) (key : ι → Shape k → J) (l : ι → Factors d)
    (hf : ∀ i s, f (key i s) = s) (hu : ∀ i s, u (key i s) = l i)
    (he : ∀ xs : List (VecQ d), 1 ≤ xs.length →
      G.rightWord xs = ∑ i, coeff (r i) (l i) xs • v i)
    (xs : List (Fin d)) (hx : xs ≠ []) :
    decode f r v key (xs.map (generator f u G)).prod =
      (xs.length : ℚ)⁻¹ • G.rightWord (xs.map letter) := by
  rw [decode,LinearMap.sum_apply]
  by_cases ht : total G xs ≤ k
  · have hm : 1 ≤ (xs.map letter).length := by
      rw [List.length_map]
      exact List.length_pos_iff.mpr hx
    rw [he _ hm,Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [LinearMap.smulRight_apply,scan_prod f u G _ _ _ (hf i) (hu i) _ hx,if_pos ht]
    by_cases hs : xs.length = r i
    · rw [hs,smul_comm]
    simp [coeff,hs]
  rw [rightWord_overflow (by omega : G.step < total G xs),smul_zero]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [LinearMap.smulRight_apply,scan_prod f u G _ _ _ (hf i) (hu i) _ hx,if_neg ht,zero_smul]

theorem present [Fintype J] (G : Model d) (hk : k = G.step)
    (r : ι → ℕ) (v : ι → VecQ d) (key : ι → Shape k → J) (l : ι → Factors d)
    (hf : ∀ i s, f (key i s) = s) (hu : ∀ i s, u (key i s) = l i)
    (he : ∀ xs : List (VecQ d), 1 ≤ xs.length →
      G.rightWord xs = ∑ i, coeff (r i) (l i) xs • v i) :
    ∃ P : Units.Presentation (ambient f) G,
      ∀ n, (P.S ⊓ (ambient f).layerQ n).map P.q = G.layerQ n := by
  apply presentation_of_products (ambient_dilates f) (lift_pure f G u) (matrices f)
    (matrices_bracket f) (decode f r v key)
  intro xs hx
  have hm : (fun i => matrices f (lift f G u i)) = generator f u G :=
    funext (matrices_lift f G u)
  rw [hm]
  exact decode_prod f u G hk r v key l hf hu he xs hx

end

#print axioms scan_prod
#print axioms decode_prod
#print axioms present
end Blocks
end Cyclic.Orders.Nil.Model
end
