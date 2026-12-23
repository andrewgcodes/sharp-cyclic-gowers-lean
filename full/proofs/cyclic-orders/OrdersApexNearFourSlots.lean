import OrdersApexNearFourDefs
import Mathlib.Data.Prod.Lex

/-! Order by gap and then by a fixed edge index. This tie breaking
is independent of the number of sites, so each site inherits the
same order on its own entries. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Pattern
open Finset
open scoped Classical Matrix
set_option autoImplicit false
variable {ι : Type} [Fintype ι] (P : Pattern ι) (m : ℕ) [NeZero m]

def rank (i j : ι) (h : P.edge i j) : ℕ ×ₗ ℕ :=
  toLex (P.wt i - P.wt j, (Fintype.equivFin P.Edge ⟨(i,j),h⟩).val)

def slotRank (q : P.Slot m) := P.rank q.val.2.1 q.val.2.2 q.property.1

def order : Fin (P.dim m) ≃ P.Slot m :=
  let e := (Fintype.equivFin (P.Slot m)).symm
  (Tuple.sort (fun i => P.slotRank m (e i))).trans e

lemma order_mono : Monotone (fun i => P.slotRank m (P.order m i)) :=
  Tuple.monotone_sort (fun i => P.slotRank m ((Fintype.equivFin (P.Slot m)).symm i))

def home (t : Fin m) (i j : ι) : Fin m := if P.mark i j then t else 0

def key (t : Fin m) (i j : ι) (h : P.edge i j) : Fin (P.dim m) :=
  (P.order m).symm ⟨(P.home m t i j,i,j),h,by unfold home;split <;> simp_all⟩

omit [Fintype ι] in
lemma home_slot (q : P.Slot m) : P.home m q.val.1 q.val.2.1 q.val.2.2 = q.val.1 := by
  rcases q.property.2 with h|h <;> simp [home,h]

lemma keys {A : Fin (P.dim m) → Prop}
    (h : ∀ t i j (he : P.edge i j), A (P.key m t i j he)) : ∀ u, A u := by
  intro u
  have hh := h (P.order m u).val.1 (P.order m u).val.2.1 (P.order m u).val.2.2
    (P.order m u).property.1
  simpa only [key,home_slot,Prod.mk.eta,Subtype.coe_eta,Equiv.symm_apply_apply] using hh

def weight (u : Fin (P.dim m)) := (ofLex (P.slotRank m (P.order m u))).1

lemma weight_key (t : Fin m) {i j : ι} (h : P.edge i j) :
    P.weight m (P.key m t i j h) = P.wt i - P.wt j := by
  rw [weight,key,Equiv.apply_symm_apply]
  rfl

lemma monotone : Monotone (P.weight m) := by
  intro i j h
  exact (Prod.Lex.le_iff.mp (P.order_mono m h)).elim (fun h => h.le) (fun h => h.1.le)

lemma key_eq_iff (t u : Fin m) {i j a b : ι} (h : P.edge i j) (g : P.edge a b) :
    P.key m t i j h = P.key m u a b g ↔
      P.home m t i j = P.home m u a b ∧ i=a ∧ j=b := by
  simp only [key,Equiv.apply_eq_iff_eq,Subtype.mk.injEq,Prod.mk.injEq]

def pack (M : Fin m → Matrix ι ι ℝ) : Vec (P.dim m) :=
  fun k => M (P.order m k).val.1 (P.order m k).val.2.1 (P.order m k).val.2.2

def strict (x : Vec (P.dim m)) (t : Fin m) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if h : P.edge i j then x (P.key m t i j h) else 0

lemma strict_key (x : Vec (P.dim m)) (t : Fin m) {i j : ι} (h : P.edge i j) :
    P.strict m x t i j = x (P.key m t i j h) := dif_pos h

lemma strict_off (x : Vec (P.dim m)) (t : Fin m) {i j : ι} (h : ¬P.edge i j) :
    P.strict m x t i j = 0 := dif_neg h

lemma strict_shared (x : Vec (P.dim m)) (t u : Fin m) {i j : ι} (h : ¬P.mark i j) :
    P.strict m x t i j = P.strict m x u i j := by
  by_cases he : P.edge i j
  · rw [P.strict_key m _ _ he,P.strict_key m _ _ he]
    exact congrArg x ((P.key_eq_iff m t u he he).mpr ⟨by simp [home,h],rfl,rfl⟩)
  rw [P.strict_off m _ _ he,P.strict_off m _ _ he]

variable [DecidableEq ι]

def read (x : Vec (P.dim m)) (t : Fin m) := (1 : Matrix ι ι ℝ) + P.strict m x t

lemma read_key (x : Vec (P.dim m)) (t : Fin m) {i j : ι} (h : P.edge i j) :
    P.read m x t i j = x (P.key m t i j h) := by
  rw [read,Matrix.add_apply,Matrix.one_apply,if_neg (P.ne h),zero_add,P.strict_key m _ _ h]

lemma read_off (x : Vec (P.dim m)) (t : Fin m) {i j : ι} (h : ¬P.edge i j) :
    P.read m x t i j = if i=j then 1 else 0 := by
  rw [read,Matrix.add_apply,P.strict_off m _ _ h,add_zero,Matrix.one_apply]

theorem valid_read (x : Vec (P.dim m)) : P.Valid m (P.read m x) where
  off t _ _ h := P.read_off m x t h
  shared t u _ _ h := by rw [read,read,Matrix.add_apply,Matrix.add_apply,P.strict_shared m x t u h]

lemma pack_key {M : Fin m → Matrix ι ι ℝ} (hM : P.Valid m M)
    (t : Fin m) {i j : ι} (h : P.edge i j) :
    P.pack m M (P.key m t i j h) = M t i j := by
  simp only [pack,key,Equiv.apply_symm_apply,home]
  split
  · rfl
  · exact hM.shared _ _ _ _ (by assumption)

lemma read_pack {M : Fin m → Matrix ι ι ℝ} (hM : P.Valid m M) : P.read m (P.pack m M) = M := by
  funext t
  ext i j
  by_cases h : P.edge i j
  · rw [P.read_key m _ _ h,P.pack_key m hM t h]
  rw [P.read_off m _ _ h,hM.off _ _ _ h]

@[simp] lemma pack_read (x : Vec (P.dim m)) : P.pack m (P.read m x) = x := by
  funext u
  revert u
  refine P.keys m ?_
  intro t i j h
  rw [P.pack_key m (P.valid_read m x) t h,P.read_key m _ _ h]

theorem read_inj : Function.Injective (P.read m) :=
  Function.LeftInverse.injective (P.pack_read m)

@[simp] lemma read_zero (t : Fin m) : P.read m 0 t = 1 := by
  ext i j
  simp [read,strict]

#print axioms read_pack
#print axioms pack_read
end Cyclic.Orders.NearFour.Pattern
end
