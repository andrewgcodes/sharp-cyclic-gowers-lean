import SharpGowersPairDefs

/-! Bilinear multiplication terms on the two weight-one blocks. -/
noncomputable section
namespace Cyclic.Sharp.Balance.Pair
open Coord Vertical
open MeasureTheory (Measure)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {d p : ℕ} (G : Model d)

variable (k : ℕ)


def wt : Fin (dim G k) → ℕ :=
  Fin.append (fun i => if G.w i < 3 then 1 else 2) (fun _ => 2)

@[simp] lemma wt_left (i : Fin d) : wt G k (Fin.castAdd _ i) =
    if G.w i < 3 then 1 else 2 := Fin.append_left _ _ _

@[simp] lemma wt_right (i : Fin (extra G k)) : wt G k (Fin.natAdd d i) = 2 :=
  Fin.append_right _ _ _

lemma wt_bounds (i : Fin (dim G k)) : 1 ≤ wt G k i ∧ wt G k i ≤ 2 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [wt_left]; split <;> decide
  · rw [wt_right]; decide

lemma wt_mono : Monotone (wt G k) := by
  intro i j
  revert j
  refine Fin.addCases (fun u j => ?_) (fun u j => ?_) i
  · refine Fin.addCases (fun v h => ?_) (fun v h => ?_) j
    · have he := G.sorted (show u ≤ v from h)
      rw [wt_left,wt_left]
      split_ifs <;> omega
    · rw [wt_right]; exact (wt_bounds G k _).2
  · refine Fin.addCases (fun v h => ?_) (fun v h => ?_) j
    · have h1 : d + u.val ≤ v.val := h
      omega
    · rw [wt_right,wt_right]

lemma wt_low {l : ℕ} (hl : l < 3) (i : Fin (count G l)) :
    wt G k (Fin.castAdd _ (place G l i).val) = 1 := by
  rw [wt_left,(place G l i).property,if_pos hl]

lemma axis_sum {r : ℕ} (x : Vec r) : (∑ i, x i • axis i 1) = x := by
  funext j
  simp [Finset.sum_apply,axis]

lemma bilinear_cross {r s b n : ℕ} {w : Fin n → ℕ} (f : Vec r →ₗ[ℝ] Vec s →ₗ[ℝ] Vec b)
    (hf : ∀ x y, integral x → integral y → integral (f x y))
    {u : Fin r → Fin n} {v : Fin s → Fin n} (hu : ∀ i, w (u i) = 1)
    (hv : ∀ j, w (v j) = 1) (l : Fin b) :
    Cross w 2 (fun x y => f (fun i => x (u i)) (fun j => y (v j)) l) := by
  have he (a : Vec r) (b : Vec s) :
      f a b l = ∑ i, ∑ j, f (axis i 1) (axis j 1) l * (a i*b j) := by
    conv_lhs => rw [← axis_sum a,← axis_sum b]
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [show (fun (x y : Vec n) => f (fun i => x (u i)) (fun j => y (v j)) l) =
    (fun x y => ∑ i, ∑ j, f (axis i 1) (axis j 1) l * (x (u i)*y (v j))) from
    funext fun x => funext fun y => he _ _]
  refine Cross.sum (p := fun i x y => ∑ j, f (axis i 1) (axis j 1) l * (x (u i)*y (v j)))
    fun i => ?_
  refine Cross.sum (p := fun j x y => f (axis i 1) (axis j 1) l * (x (u i)*y (v j)))
    fun j => ?_
  obtain ⟨z,hz⟩ := hf (axis i 1) (axis j 1) (by simpa using axis_int i 1)
    (by simpa using axis_int j 1) l
  have h := Cross.scale (w := w) (z:ℚ) (Cross.pair (u i) (v j))
  rw [hz]
  simpa only [hu,hv,Rat.cast_intCast] using h

lemma C_cross (i : Fin (count G 2)) :
    Cross (wt G k) 2 (fun x y => C G (hori G k x) (hori G k y) i) := by
  simp only [← Clinear_apply]
  exact bilinear_cross (Clinear G) (fun x y hx hy => by
    rw [Clinear_apply]; exact C_integral G hx hy)
    (wt_low G k (by decide : 1 < 3)) (wt_low G k (by decide : 1 < 3)) i

lemma D_cross (i : Fin (count G 3)) :
    Cross (wt G k) 2 (fun x y => -D G (hori G k y) (diff G k x) i) := by
  simp only [← Dlinear_apply]
  exact (bilinear_cross (Dlinear G).flip (fun x y hx hy => by
    rw [LinearMap.flip_apply,Dlinear_apply]; exact D_integral G hy hx)
    (wt_low G k (by decide : 2 < 3)) (wt_low G k (by decide : 1 < 3)) i).neg

#print axioms C_cross
#print axioms D_cross

end Cyclic.Sharp.Balance.Pair
end
