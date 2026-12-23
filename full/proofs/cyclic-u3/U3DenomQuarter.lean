import U3DenomCarries

/-! Select one joint box of quarter intervals in the original r
coordinates. The higher integer digits have fractional part zero. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.U3.Denom
open Cube (len)
open Predict (graph InBox)
set_option autoImplicit false

variable {n c d p r : ℕ} [NeZero p]


omit [NeZero p] in
theorem digits_count (n : ℕ) (T : Finset (ZMod p)) (W : Fin r → ℕ)
    (z : ZMod p → Fin r → ℤ) :
    len (T.image (fun x => digits n p W (z x))) ≤ 2^(n*dim n W) := by
  let f := fun (u : Fin (dim n W) → Fin (2^n)) j => (u j).val
  let g := fun (u : Fin (dim n W) → Fin (2^n)) j => (f u j : ℤ)
  have hs : T.image (fun x => digits n p W (z x)) ⊆ univ.image g := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    let u := fun j : Fin (dim n W) =>
      let t := position n W j
      (⟨(shifted p (W t.1) (z x t.1)/p)/(2^n)^t.2.val % (2^n),
        Nat.mod_lt _ (by positivity)⟩ : Fin (2^n))
    exact mem_image.mpr ⟨u,mem_univ _,rfl⟩
  apply ((Cube.len_mono hs).trans (Cube.len_image _ _)).trans_eq
  simp [len,pow_mul]

def quarter (x : ℝ) : Fin 4 :=
  ⟨⌊4*Int.fract x⌋₊, (Nat.floor_lt (by positivity : (0:ℝ) ≤ 4*Int.fract x)).mpr
    (by norm_num; linarith only [Int.fract_lt_one x])⟩

theorem quarter_bounds (x : ℝ) :
    Int.fract x ∈ Set.Ico (((quarter x).val:ℝ)/4) (((quarter x).val:ℝ)/4+1/4) := by
  rw [Set.mem_Ico]
  change (↑⌊4*Int.fract x⌋₊:ℝ)/4 ≤ _ ∧ _ < (↑⌊4*Int.fract x⌋₊:ℝ)/4+1/4
  have h₁ := Nat.floor_le (show (0:ℝ) ≤ 4*Int.fract x by positivity)
  have h₂ := Nat.lt_floor_add_one (4*Int.fract x)
  constructor <;> linarith only [h₁,h₂]

theorem quarter_box {X : Type} (D : Finset X) (f : X → Fin r → ℝ) :
    ∃ T ⊆ D, len D ≤ 4^r * len T ∧ ∃ lo : Fin r → ℝ,
      ∀ x ∈ T, ∀ i, Int.fract (f x i) ∈ Set.Ico (lo i) (lo i+1/4) := by
  let label := fun x i => quarter (f x i)
  let fibre := fun y => D.filter (fun x => label x = y)
  obtain ⟨u,_,hu⟩ := exists_max_image univ (fun y => len (fibre y)) univ_nonempty
  refine ⟨fibre u,filter_subset _ _,?_,fun i => (u i).val/4,?_⟩
  · have hs : D ⊆ univ.biUnion fibre :=
      fun x hx => mem_biUnion.mpr ⟨label x,mem_univ _,mem_filter.mpr ⟨hx,rfl⟩⟩
    apply ((Cube.len_mono hs).trans (Cube.len_biUnion univ fibre hu)).trans_eq
    simp [len]
  · intro x hx i
    have he : label x = u := (mem_filter.mp hx).2
    rw [← he]
    exact quarter_bounds _

#print axioms digits_count
#print axioms quarter_box
end Cyclic.U3.Denom
end
