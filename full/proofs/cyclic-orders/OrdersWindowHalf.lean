import OrdersWindowPairs

/-! Embedding the index box in cyclic groups twice as
large gains exact additivity at a constant loss of density. -/
noncomputable section
namespace Cyclic.Orders.Joint.Window
open Finset Sharp
open Cube (pr pr_mono pr_range pr_congr pr_pair pr_pair_rev)
open Counting (size)
open scoped Classical BigOperators
set_option autoImplicit false
variable {X Z I V : Type} [Fintype X] [Fintype I] [Fintype Z] [Fintype V]
    [Nonempty X] [Nonempty I] [Nonempty Z] {n t k s : ℕ} {r α : ℝ}



open NearFour.Sweep (site)
variable {p m : ℕ} [Fact (Nat.Prime p)] [NeZero m]

def index (i : Mesh m) : Corners.Triple (2*m) := fun a => ((i a).val:ZMod (2*m))

omit [NeZero m] in
lemma index_inj : Function.Injective (index (m:=m)) := by
  intro i j he
  funext a
  have h := congrArg ZMod.val (congrFun he a)
  apply Fin.ext
  unfold index at h
  rw [ZMod.val_natCast_of_lt (show (i a).val < 2*m by omega),
    ZMod.val_natCast_of_lt (show (j a).val < 2*m by omega)] at h
  exact h

def image (A : Mesh m → Prop) (x : Corners.Triple (2*m)) := ∃ i, A i ∧ index i = x

lemma size_half (m : ℕ) [NeZero m] : size (Corners.Triple (2*m)) = 8 * size (Mesh m) := by
  simp only [size,Corners.Triple,Mesh,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  push_cast
  ring

theorem image_mass (A : Mesh m → Prop) :
    pr A = 8 * pr (image A) := by
  have h : univ.filter (image A) = (univ.filter A).image index := by
    ext x
    simp only [mem_filter,mem_univ,true_and,image,mem_image]
  rw [Cube.pr_num,Cube.pr_num,size_half]
  unfold Counting.num
  rw [h,card_image_of_injective _ index_inj]
  have hm : 0 < size (Mesh m) := Counting.size_pos _
  field_simp

theorem image_large {A : Mesh m → Prop} (hp : eps k ≤ pr A) :
    eps (k+3) ≤ pr (image A) := by
  rw [image_mass] at hp
  rw [Ordered.eps_add']
  norm_num [eps] at hp ⊢
  linarith

#print axioms image_mass
#print axioms image_large
end Cyclic.Orders.Joint.Window
end
