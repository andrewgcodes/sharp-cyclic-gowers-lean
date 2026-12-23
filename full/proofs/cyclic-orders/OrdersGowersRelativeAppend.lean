import OrdersGowersRelativeRound

/-! View the displacement as a single vector with the visible entries
first. The two step arguments still have exactly m coordinates. -/
noncomputable section
namespace Cyclic.Orders.Relative
open Finset
open NearFour (Vec BiAffine)
open NearFour.Exact (Congruent)
open scoped BigOperators
set_option autoImplicit false
variable {p m d e n : ℕ} {γ : Fin m → ZMod p} {χ : Fin d → ZMod p}
  {i : Fin m} {U : Vec d} {P : BiAffine m m} {Q : Fin d → BiAffine m m}
  {x y : Vec m} {ν : ZMod p}

def split : Vec (m+d) →ₗ[ℝ] Vec m × Vec d :=
  (LinearMap.pi fun j : Fin m =>
    (LinearMap.proj (j.castAdd d) : Vec (m+d) →ₗ[ℝ] ℝ)).prod
    (LinearMap.pi fun j : Fin d => (LinearMap.proj (j.natAdd m) : Vec (m+d) →ₗ[ℝ] ℝ))

def joined (i : Fin m) (c : Fin d → ℤ) (P : BiAffine m m) (Q : Fin d → BiAffine m m)
    (x y : Vec m) : Vec (m+d) →ₗ[ℝ] ℝ :=
  (form i c P Q x y).comp split

theorem joined_append (i : Fin m) (c : Fin d → ℤ) (P : BiAffine m m)
    (Q : Fin d → BiAffine m m) (x y l : Vec m) (w : Vec d) :
    joined i c P Q x y (Fin.append l w) =
      l i * P.eval x y + ∑ j, ((c j:ℝ) * l i - w j) * (Q j).eval x y := by
  have h : split (Fin.append l w) = (l,w) := by
    apply Prod.ext
    · funext j
      exact Fin.append_left _ _ _
    funext j
    exact Fin.append_right _ _ _
  rw [joined,LinearMap.comp_apply,h,form_apply]

lemma split_congruent {t : ZMod p} {v : Vec (m+d)}
    (h : Congruent (Fin.append γ χ) t v) :
    Congruent γ t (split v).1 ∧ Congruent χ t (split v).2 := by
  constructor
  · intro j
    have hx := h (j.castAdd d)
    rw [Fin.append_left] at hx
    exact hx
  intro j
  have hx := h (j.natAdd m)
  rw [Fin.append_right] at hx
  exact hx

lemma split_bound (v : Vec (m+d)) : max ‖(split v).1‖ ‖(split v).2‖ ≤ ‖v‖ := by
  apply max_le
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun j => norm_le_pi_norm v (j.castAdd d))
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun j => norm_le_pi_norm v (j.natAdd m))

theorem Tracks.append {V : (Vec m × Vec d) →ₗ[ℝ] ℝ} {B : ℝ} (h : Tracks γ χ B V ν)
    (hB : 0 ≤ B) (ψ : Fin e → ZMod p) :
    NearFour.Exact.Tracks (Fin.append γ χ) ψ B (V.comp split) ν := by
  intro t v w hv _
  obtain ⟨hl,hw⟩ := split_congruent hv
  obtain ⟨z,hz⟩ := h t _ _ hl hw
  exact ⟨z,hz.trans (mul_le_mul_of_nonneg_left ((split_bound v).trans (le_max_left _ _)) hB)⟩

theorem Represents.tracks_joined [NeZero p] (h : Represents n U P Q x y ν)
    (hd : d ≤ 2^n) (hi : γ i = 1) (ψ : Fin e → ZMod p) :
    NearFour.Exact.Tracks (Fin.append γ (frequencies p (rounded U))) ψ (2^(2*n+1))
      (joined i (rounded U) P Q x y) ν :=
  (h.tracks hd hi).append (by positivity) ψ

#print axioms joined_append
#print axioms Represents.tracks_joined
end Cyclic.Orders.Relative
end
