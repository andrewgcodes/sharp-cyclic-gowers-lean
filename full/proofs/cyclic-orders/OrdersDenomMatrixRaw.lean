import OrdersDenomMatrixLaw

/-! An axis is an elementary transvection. Of its ordered products
with a second elementary direction, at most one is nonzero. This
gives a single signed axis for each nontrivial commutator. -/

noncomputable section
namespace Cyclic.Orders.Nil.Tri
open Finset
open scoped Classical Matrix BigOperators
set_option autoImplicit false
variable {ι : Type} [Fintype ι]

section Algebra
variable {A : Type} [Ring A] {x y : A}

theorem shear_comm (hx : x*x = 0) (hy : y*y = 0) (h : x*y = 0 ∨ y*x = 0) :
    (1+x)*(1+y)*((1+ -x)*(1+ -y)) = 1+(x*y-y*x) := by
  have hxy : x*y*x = 0 := by
    rcases h with h|h
    · rw [h,zero_mul]
    · rw [mul_assoc,h,mul_zero]
  have hyx : y*x*y = 0 := by
    rcases h with h|h
    · rw [mul_assoc,h,mul_zero]
    · rw [h,zero_mul]
  have hyy : x*y*y = 0 := by rw [mul_assoc,hy,mul_zero]
  simp only [add_mul,mul_add,one_mul,mul_one,mul_neg,neg_mul,← mul_assoc,hx,hy,hxy,hyx,hyy,zero_mul]
  abel

end Algebra

variable (w : ι → ℕ) [DecidableEq ι]

theorem strict_axis {a b : ι} (h : w a < w b) (s : ℝ) :
    strict w (axis (key w a b h) s) = Matrix.single a b s := by
  ext i j
  by_cases hij : w i < w j
  · rw [strict_key w _ hij,axis,Matrix.single_apply]
    simp only [key,Equiv.apply_eq_iff_eq,Subtype.mk.injEq,Prod.mk.injEq]
    simp only [eq_comm (a := i) (b := a),eq_comm (a := j) (b := b)]
  · rw [strict_off w _ hij,Matrix.single_apply_of_ne]
    rintro ⟨rfl,rfl⟩
    exact hij h

theorem read_axis {a b : ι} (h : w a < w b) (s : ℝ) :
    read w (axis (key w a b h) s) = 1 + Matrix.single a b s := by
  rw [read,strict_axis]

@[simp] theorem read_zero : read w 0 = 1 := by
  have he : strict w 0 = 0 := by
    ext i j
    simp [strict]
  rw [read,he,add_zero]

theorem join_axis (i : Fin (dim w)) (s t : ℝ) :
    join w (axis i s) (axis i t) = axis i (s+t) := by
  revert i
  refine keys w ?_
  intro a b h
  apply read_injective w
  rw [read_join,read_axis,read_axis,read_axis,mul_add,mul_one,add_mul,one_mul,
    Matrix.single_mul_single_of_ne s a b a (ne_of_apply_ne w h.ne') t,
    add_zero,add_assoc,Matrix.single_add]

variable (k : ℕ) (hw : ∀ a, w a ≤ k)

def raw : Raw (dim w) where
  step := k
  w := weight w
  positive := keys w fun a b h => by rw [weight_key]; omega
  degree := keys w fun a b h => by rw [weight_key]; exact (Nat.sub_le _ _).trans (hw b)
  sorted := monotone w
  mul := join w
  assoc := join_assoc w
  axis_add := join_axis w
  law := join_law w
  mul_integral := join_integral w

theorem basic_comm {a b c d : ι} (h : w a < w b) (g : w c < w d) (s t : ℝ) :
    read w ((raw w k hw).commAxis (key w a b h) (key w c d g) s t) =
    1 + (Matrix.single a b s * Matrix.single c d t -
      Matrix.single c d t * Matrix.single a b s) := by
  simp only [Raw.commAxis,raw,read_join,read_axis,← Matrix.single_neg]
  apply shear_comm
  · exact Matrix.single_mul_single_of_ne _ _ _ _ (ne_of_apply_ne w h.ne') _
  · exact Matrix.single_mul_single_of_ne _ _ _ _ (ne_of_apply_ne w g.ne') _
  by_cases hbc : b = c
  · right
    exact Matrix.single_mul_single_of_ne _ _ _ _ (ne_of_apply_ne w (by subst c; omega)) _
  · left
    exact Matrix.single_mul_single_of_ne _ _ _ _ hbc _

theorem unit_comm : (raw w k hw).UnitComm := by
  unfold Raw.UnitComm
  refine keys w ?_
  intro a b hab
  refine keys w ?_
  intro c d hcd
  by_cases hbc : b = c
  · subst c
    refine Or.inr (Or.inl ⟨key w a d (hab.trans hcd),fun s t => ?_⟩)
    apply read_injective w
    rw [basic_comm,read_axis,Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne t b d a (ne_of_apply_ne w (hab.trans hcd).ne') s,sub_zero]
  by_cases hda : d = a
  · subst d
    refine Or.inr (Or.inr ⟨key w c b (hcd.trans hab),fun s t => ?_⟩)
    apply read_injective w
    rw [basic_comm,read_axis,Matrix.single_mul_single_of_ne s a b c hbc t,
      Matrix.single_mul_single_same,zero_sub,Matrix.single_neg,mul_comm t]
  left
  intro s t
  apply read_injective w
  rw [basic_comm,read_zero,Matrix.single_mul_single_of_ne s a b c hbc t,
    Matrix.single_mul_single_of_ne t c d a hda s,sub_zero,add_zero]

#print axioms raw
#print axioms unit_comm
end Cyclic.Orders.Nil.Tri
end
