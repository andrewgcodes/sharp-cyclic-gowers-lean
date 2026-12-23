import GowersAverage

/-! Fibre identities for arbitrary axes and the global positive operator. -/

noncomputable section
open Finset
open scoped BigOperators
namespace Cyclic.Gowers.Glue
set_option autoImplicit false

variable {α β : Type} {τ γ ε J L : ℝ}
variable {p k d m : ℕ} [NeZero p]

section
omit [NeZero p]

@[simp] theorem axis_same (i : Fin (d+1)) (a : X p d) (t : ZMod p) :
    axis i a t i = t := Fin.insertNth_apply_same ..

@[simp] theorem axis_other (i : Fin (d+1)) (a : X p d) (t : ZMod p) (j : Fin d) :
    axis i a t (i.succAbove j) = a j := Fin.insertNth_apply_succAbove ..

def eraseAxis (i : Fin (d+1)) (x : X p (d+1)) : X p d := fun j => x (i.succAbove j)

@[simp] theorem erase_axis (i : Fin (d+1)) (a : X p d) (t : ZMod p) :
    eraseAxis i (axis i a t) = a := by funext j; simp [eraseAxis]

@[simp] theorem axis_erase (i : Fin (d+1)) (x : X p (d+1)) :
    axis i (eraseAxis i x) (x i) = x := Fin.insertNth_eq_iff.mpr ⟨rfl,rfl⟩

theorem update_axis (i : Fin (d+1)) (a : X p d) (t u : ZMod p) :
    Function.update (axis i a t) i u = axis i a u := by
  funext j
  rcases i.eq_self_or_eq_succAbove j with rfl|⟨j,rfl⟩
  · simp
  · simp [Fin.succAbove_ne]

end

theorem axis_expect (i : Fin (d+1)) (F : X p (d+1) → ℝ) :
    (𝔼 x, F x) = 𝔼 a, 𝔼 t, F (axis i a t) := by
  let E := Fin.insertNthEquiv (fun _ => ZMod p) i
  rw [← Fintype.expect_equiv E (fun z => F (E z)) _ (fun _ => rfl), ← univ_product_univ,
    expect_product, expect_comm]
  rfl

omit [NeZero p] in
theorem axis_forall (i : Fin (d+1)) {P : X p (d+1) → Prop}
    (h : ∀ a t, P (axis i a t)) : ∀ x, P x := fun x => by
  simpa only [axis_erase] using h (eraseAxis i x) (x i)

theorem axis_faces (i : Fin (d+1)) : (univ.erase i).powerset =
    univ.map (mapEmbedding i.succAboveEmb).toEmbedding := by
  symm
  apply eq_of_subset_of_card_le
  · intro s hs
    obtain ⟨w,_,rfl⟩ := mem_map.mp hs
    refine mem_powerset.mpr fun j hj => ?_
    obtain ⟨u,_,rfl⟩ := mem_map.mp (show j ∈ w.map i.succAboveEmb from hj)
    exact mem_erase.mpr ⟨i.succAbove_ne u, mem_univ _⟩
  · simp

omit [NeZero p] in
theorem realFace_axis (i : Fin (d+1)) (a : X p d) (f : ZMod p → ℝ) (t : ZMod p) :
    realFace i f (axis i a t) = faceFn f a := by
  funext x
  rw [realFace, axis_faces, prod_map]
  simp [faceFn, vertex, sum_map]

theorem S_axis (i : Fin (d+1)) (a : X p d) (f : ZMod p → ℝ) (t : ZMod p) :
    S f (axis i a t) = autocorrR (faceFn f a) t := by
  have h := S_update i f (axis i a t) t
  rwa [update_axis, realFace_axis] at h

def op (W : Weights (X p k)) (τ : ℝ) (i : Fin k) (F : X p k → ℝ) (x : X p k) :=
  W.avg τ x (Function.update x i) (fun u => F (Function.update x i u))

theorem op_unit (W : Weights (X p k)) (hτ : 0 < τ) (i : Fin k) {F : X p k → ℝ}
    (hF : unit F) : unit (op W τ i F) := fun x => W.avg_unit hτ x _ (fun _ => hF _)

variable (W : Weights (X p (d+1))) (i : Fin (d+1)) (F G : X p (d+1) → ℝ)

theorem op_axis (a : X p d) (t : ZMod p) :
    op W τ i F (axis i a t) = W.avg τ (axis i a t) (axis i a) (F ∘ axis i a) := by
  have he : Function.update (axis i a t) i = axis i a := funext (update_axis i a t)
  simp only [op, he, Function.comp_def]

theorem ip_axis : ip F G = 𝔼 a, ip (F ∘ axis i a) (G ∘ axis i a) :=
  axis_expect _ _

theorem energy_axis : energy F = 𝔼 a, energy (F ∘ axis i a) :=
  axis_expect _ _

theorem op_symmetric : ip F (op W τ i G) = ip G (op W τ i F) := by
  rw [ip_axis i, ip_axis i G]
  simp only [Function.comp_def, op_axis]
  exact expect_congr rfl fun a _ => W.self_adjoint (axis i a) _ _

theorem op_positive (hτ : 0 < τ) : energy (op W τ i F) ≤ ip F (op W τ i F) := by
  rw [energy_axis i, ip_axis i]
  simp only [Function.comp_def, op_axis]
  exact expect_le_expect fun a _ => W.positive hτ (axis i a) _

theorem op_contract (hτ : 0 < τ) : energy (op W τ i F) ≤ energy F := by
  linarith [op_positive W i F hτ, ip_energy F (op W τ i F)]

theorem op_smooth (hτ : 0 < τ) (hγ : 0 ≤ γ) (hJ : W.J * τ ≤ γ^2/4) (hf : unit F)
    (hv : ∀ a t u j, 0 < W.w (axis i a t) j → 0 < W.w (axis i a u) j →
      |F (axis i a t) - F (axis i a u)| ≤ γ/2) :
    err F (op W τ i F) ≤ γ^2 := by
  unfold err
  rw [energy_axis i]
  simp only [Function.comp_def, op_axis]
  refine expect_le univ_nonempty fun a _ => ?_
  exact W.smoothing hτ hγ hJ (axis i a) (f := F ∘ axis i a) (fun _ => hf _) (hv a)

#print axioms S_axis
#print axioms op_positive
#print axioms op_smooth
end Cyclic.Gowers.Glue
