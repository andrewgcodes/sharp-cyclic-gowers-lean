import OrdersCoordQuantDefs

/-! Weighted dilation is multiplicative on matrix entries because
weights add along every path. It commutes with collection in the
ordered basis and so is diagonal in both charts. -/
noncomputable section
namespace Cyclic.Orders.Nil.Tri.Quant
open Finset
open scoped Classical
set_option autoImplicit false
variable {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → ℕ)
  (k : ℕ) (hw : ∀ a, w a ≤ k)

omit [DecidableEq ι] in
def dil (c : ℝ) (x : Vec (dim w)) : Vec (dim w) := fun i => c^(weight w i)*x i

omit [DecidableEq ι] in
lemma dil_zero (c : ℝ) : dil w c 0 = 0 := by ext; simp [dil]

omit [DecidableEq ι] in
lemma dil_axis (c : ℝ) (x : Vec (dim w)) (i : Fin (dim w)) :
    dil w c (axis i (x i)) = axis i (dil w c x i) := by
  ext j
  by_cases hj : j = i <;> simp [dil,axis,hj]

lemma dil_join (c : ℝ) (x y : Vec (dim w)) :
    dil w c (join w x y) = join w (dil w c x) (dil w c y) := by
  funext i
  revert i
  refine keys w ?_
  intro a b h
  have he : c^(weight w (key w a b h)) *
      (∑ j, strict w x a j * strict w y j b) =
      ∑ j, strict w (dil w c x) a j * strict w (dil w c y) j b := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    by_cases hj : w a < w j
    · by_cases hj' : w j < w b
      · simp only [strict_key w _ hj,strict_key w _ hj',dil,weight_key]
        rw [show w b - w a = (w j - w a) + (w b - w j) by omega,pow_add]
        ring
      simp [strict_off w _ hj']
    simp [strict_off w _ hj]
  rw [← join_correction w x y h,← join_correction w (dil w c x) (dil w c y) h] at he
  simp only [dil,mul_sub,mul_add] at he ⊢
  exact sub_left_inj.mp he

lemma collect_dil (c : ℝ) (x : Vec (dim w)) (j : ℕ) :
    (raw w k hw).collect (dil w c x) j = dil w c ((raw w k hw).collect x j) := by
  induction j with
  | zero => exact (dil_zero w c).symm
  | succ j ih =>
    by_cases hj : j < dim w
    · rw [Raw.collect,Raw.collect,dif_pos hj,dif_pos hj,ih]
      exact (dil_join w c ((raw w k hw).collect x j) (axis ⟨j,hj⟩ (x ⟨j,hj⟩))).trans
        (by rw [dil_axis]; rfl)
        |>.symm
    rw [Raw.collect,Raw.collect,dif_neg hj,dif_neg hj,ih]

lemma encode_dil (c : ℝ) (x : Vec (dim w)) :
    (raw w k hw).encode (dil w c x) = dil w c ((raw w k hw).encode x) :=
  collect_dil w k hw c x _

lemma dil_mul (c : ℝ) (x y : Vec (dim w)) :
    dil w c ((model w k hw).mul x y) = (model w k hw).mul (dil w c x) (dil w c y) := by
  apply (raw w k hw).encode_injective
  simp only [model,encode_dil,Raw.encode_mul]
  exact dil_join w c _ _

def dilHom (b : ℕ) : (model w k hw).Hom (model w k hw) where
  toFun := dil w b
  mul := dil_mul w k hw b
  level n x hx := by
    intro i hi
    rw [dil,hx i hi,mul_zero]
  lattice x hx := by
    intro i
    obtain ⟨z,hz⟩ := hx i
    exact ⟨(b:ℤ)^weight w i*z,by rw [dil,hz,Int.cast_mul,Int.cast_pow,Int.cast_natCast]⟩

#print axioms encode_dil
#print axioms dilHom
end Cyclic.Orders.Nil.Tri.Quant

namespace Cyclic.Orders.Nil.Bin
open scoped Classical
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

def dilation : (representation G).model.Hom (representation G).model :=
  Tri.Quant.dilHom (grade G) G.step (representation G).degree 2

theorem dilation_apply (x : Vec (Tri.dim (grade G))) (i : Fin (Tri.dim (grade G))) :
    (dilation G).toFun x i = (2:ℝ)^((representation G).model.w i) * x i := by
  change ((2:ℕ):ℝ)^((representation G).model.w i) * x i = _
  rw [Nat.cast_ofNat]

#print axioms dilation_apply
end Cyclic.Orders.Nil.Bin
