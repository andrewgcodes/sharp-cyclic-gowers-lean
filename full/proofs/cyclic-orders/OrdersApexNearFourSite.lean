import OrdersApexNearFourGroup
import OrdersApexClock

/-! The one-site restriction selects ordered coordinates. Sorting by
the edge index before the site makes this a projection of ordered
words as well as an exact matrix projection. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Pattern
open Nil (Model Raw axis integral cut axis_support)
open scoped Classical Matrix
set_option autoImplicit false
variable {ι : Type} [Fintype ι] (P : Pattern ι) (m : ℕ) [NeZero m]

def index (t : Fin m) (j : Fin (P.dim 1)) : Fin (P.dim m) :=
  P.key m t (P.order 1 j).val.2.1 (P.order 1 j).val.2.2 (P.order 1 j).property.1

lemma index_key (t : Fin m) (u : Fin 1) {i j : ι} (h : P.edge i j) :
    P.index m t (P.key 1 u i j h) = P.key m t i j h := by
  simp only [index,key,Equiv.apply_symm_apply]

lemma index_rank (t : Fin m) (j : Fin (P.dim 1)) :
    P.slotRank m (P.order m (P.index m t j)) = P.slotRank 1 (P.order 1 j) := by
  rw [index,key,Equiv.apply_symm_apply]
  rfl

lemma one_rank_inj : Function.Injective (P.slotRank 1) := by
  intro a b he
  let f (q : P.Slot 1) : P.Edge := ⟨q.val.2,q.property.1⟩
  have hv : (Fintype.equivFin P.Edge (f a)).val = (Fintype.equivFin P.Edge (f b)).val :=
    congrArg (fun r : ℕ ×ₗ ℕ => (ofLex r).2) he
  have h := (Fintype.equivFin P.Edge).injective (Fin.ext hv)
  exact Subtype.ext (Prod.ext (Subsingleton.elim _ _) (congrArg Subtype.val h))

lemma index_reflect (t : Fin m) {i j : Fin (P.dim 1)} (h : P.index m t i ≤ P.index m t j) :
    i ≤ j := by
  have h' := P.order_mono m h
  change P.slotRank m (P.order m _) ≤ P.slotRank m (P.order m _) at h'
  rw [P.index_rank,P.index_rank] at h'
  by_contra! hj
  have he := le_antisymm h' (P.order_mono 1 hj.le)
  exact hj.ne' ((P.order 1).injective (P.one_rank_inj he))

def site (t : Fin m) (x : Vec (P.dim m)) : Vec (P.dim 1) := fun j => x (P.index m t j)

lemma site_key (t : Fin m) (x : Vec (P.dim m)) (u : Fin 1) {i j : ι} (h : P.edge i j) :
    P.site m t x (P.key 1 u i j h) = x (P.key m t i j h) := by rw [site,index_key]

lemma site_axis (t u : Fin m) {i j : ι} (h : P.edge i j) (s : ℝ) :
    P.site m t (axis (P.key m u i j h) s) =
      axis (P.key 1 0 i j h) (P.select m t u i j s) := by
  funext k; revert k
  refine P.keys 1 ?_
  intro a l r g
  rw [P.site_key]
  simp only [axis,P.key_eq_iff,Subsingleton.elim (P.home 1 a l r) (P.home 1 0 i j),true_and]
  by_cases hl : l = i
  · subst l
    by_cases hr : r = j
    · subst r; simp [select]
    simp [hr]
  simp [hl]

lemma site_norm (t : Fin m) (x : Vec (P.dim m)) : ‖P.site m t x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => norm_le_pi_norm x (P.index m t j)

variable [DecidableEq ι]

lemma matrix_axis (u t : Fin m) {i j : ι} (h : P.edge i j) (s : ℝ) :
    P.matrix m (axis (P.key m u i j h) s) t =
      1 + Matrix.single i j (P.select m t u i j s) := by
  rw [matrix,Raw.encode_axis,read_axis]

lemma site_matrix_axis (t : Fin m) (i : Fin (P.dim m)) (s : ℝ) :
    P.matrix 1 (P.site m t (axis i s)) 0 = P.matrix m (axis i s) t := by
  revert i
  refine P.keys m ?_
  intro u i j h
  rw [P.site_axis,P.matrix_axis,P.matrix_axis]
  simp [select]

lemma site_ordered (t : Fin m) (x y : Vec (P.dim m))
    (h : ∀ i j, x i ≠ 0 → y j ≠ 0 → i ≤ j) :
    P.site m t ((P.model m).mul x y) =
      (P.model 1).mul (P.site m t x) (P.site m t y) := by
  rw [(P.model m).ordered x y h,(P.model 1).ordered (P.site m t x) (P.site m t y) (fun i j hx hy =>
    P.index_reflect m t (h _ _ hx hy))]
  rfl

theorem site_matrix (t : Fin m) (x : Vec (P.dim m)) :
    P.matrix 1 (P.site m t x) 0 = P.matrix m x t := by
  induction x using (P.model m).ordered_induction with
  | h0 =>
    rw [show P.site m t 0 = 0 from rfl,matrix_zero,matrix_zero]
    rfl
  | step x i ih =>
    have hh : ∀ a b, cut x i.val a ≠ 0 → axis i (x i) b ≠ 0 → a ≤ b := by
      intro a b ha hb
      rw [axis_support hb]
      by_contra hn
      exact ha (if_neg (not_lt.mpr (le_of_not_ge hn)))
    rw [P.site_ordered m t _ _ hh,P.matrix_mul,P.matrix_mul,Pi.mul_apply,Pi.mul_apply,
      P.site_matrix_axis,ih]

theorem one_inj : Function.Injective (fun x => P.matrix 1 x 0) := by
  intro x y he
  apply P.matrix_inj 1
  funext t
  rw [Subsingleton.elim t 0]
  exact he

def siteHom (t : Fin m) : (P.model m).Hom (P.model 1) where
  toFun := P.site m t
  mul x y := by
    apply P.one_inj
    simp only [P.site_matrix,P.matrix_mul,Pi.mul_apply]
  level n x hx := by
    refine P.keys 1 ?_
    intro u i j h hk
    rw [P.site_key]
    apply hx
    change P.weight m _ < n
    change P.weight 1 _ < n at hk
    rwa [weight_key,← weight_key P 1 u h]
  lattice x hx i := hx (P.index m t i)

theorem dist_site_le (t : Fin m) (x y : Vec (P.dim m)) :
    (P.model 1).dist (P.site m t x) (P.site m t y) ≤ (P.model m).dist x y := by
  have h := ((P.siteHom m t).nonexpanding (P.site_norm m t)).dist_le_mul
    ((P.model m).project x) ((P.model m).project y)
  rw [NNReal.coe_one,one_mul] at h
  exact h

#print axioms site_matrix
#print axioms siteHom
#print axioms dist_site_le
end Cyclic.Orders.NearFour.Pattern
end
