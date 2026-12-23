import SharpCoordSparseCoords
import CoordResolutionGroup

/-! Verification of the ordered multiplication and weighted polynomial laws. -/
noncomputable section
namespace Cyclic.Sharp.Sparse.Shift
open Coord Finset
open Coord.Resolution (dot quad)
set_option autoImplicit false
variable {ι κ : Type} {t : ι → ℕ} {r : ℕ} [DecidableEq ι] (τ : ι)

lemma op_ordered (g h : Elt κ t r)
    (ho : ∀ a b, get g a ≠ 0 → get h b ≠ 0 → priority τ a ≤ priority τ b)
    (s : Slot κ t r) : get (op τ g h) s = get g s + get h s := by
  have hc (i : ι) : ∑ j, g.p.tcoord i j * h.p.s i j = 0 := by
    apply sum_eq_zero
    intro j _
    by_contra hn
    have e := ho (.tc i j) (.s i j) (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)
    simp [priority] at e
  have hlin (i : ι) : Resolution.lin (matrix τ g i) h.a = 0 ∧
      dot (g.B i) h.a = 0 ∧ quad (matrix τ g i) h.a = 0 := by
    by_cases ht : h.a = 0
    · simp [ht]
    obtain ⟨j,hj⟩ := Function.ne_iff.mp ht
    have ha : g.A = 0 := by
      funext q
      by_contra hq
      have e := ho (.quad q) (.time j) hq hj
      simp [priority] at e
    have hb : g.B i = 0 := by
      funext l
      by_contra hl
      have e := ho (.aff i l) (.time j) hl hj
      simp only [priority] at e
      split_ifs at e <;> omega
    simp [matrix,ha,hb]
  cases s with
  | v i => simp [get,op,eval,target,Resolution.ev,hc,(hlin i).2.1,(hlin i).2.2]
  | aff i j => simp [get,op,(hlin i).1]
  | _ => rfl

variable [Fintype ι] [Fintype κ]

def join (x y : Vec (dim κ t r)) := pack τ (op τ (read τ x) (read τ y))

lemma ordered (x y : Vec (dim κ t r))
    (ho : ∀ i j, x i ≠ 0 → y j ≠ 0 → i ≤ j) : join τ x y = x+y := by
  funext i; revert i
  refine keys τ (κ := κ) (t := t) (r := r) ?_
  intro s
  have h (a b : Slot κ t r) (ha : get (read τ x) a ≠ 0) (hb : get (read τ y) b ≠ 0) :
      priority τ a ≤ priority τ b := by
    rw [read_get] at ha hb
    exact key_mono τ (ho _ _ ha hb)
  rw [join,pack_key,op_ordered τ _ _ h,read_get,read_get,Pi.add_apply]

lemma pair {a b : Slot κ t r} {n : ℕ} (h : wt τ a + wt τ b ≤ n) :
    Cross (weight τ κ t r) n (fun x y => get (read τ x) a * get (read τ y) b) := by
  simp only [read_get]
  exact Cross.mono (by simpa only [weight_key] using h)
    (Cross.pair (w := weight τ κ t r) (key τ a) (key τ b))

lemma cross_lin (j : Fin r) :
    Cross (weight τ κ t r) 2 (fun x y => Resolution.lin (read τ x).A (read τ y).a j) := by
  unfold Resolution.lin dot
  refine Cross.sum (p := fun k x y => (read τ x).A s(j,k) * (read τ y).a k) ?_
  intro k
  exact pair τ (a := .quad s(j,k)) (b := .time k) le_rfl

lemma cross_quad :
    Cross (weight τ κ t r) 3 (fun x y => quad (read τ x).A (read τ y).a) := by
  have h1 : Cross (weight τ κ t r) 3 (fun x y =>
      dot (Resolution.lin (read τ x).A (read τ y).a) (read τ y).a) := by
    unfold dot
    refine Cross.sum (p := fun j x y =>
      Resolution.lin (read τ x).A (read τ y).a j * (read τ y).a j) ?_
    intro j
    have h := (cross_lin (κ := κ) (t := t) τ j).right (key τ (.time j : Slot κ t r))
    rw [weight_key,wt] at h
    convert h using 1
    funext x y
    exact mul_comm _ _
  have h2 : Cross (weight τ κ t r) 3 (fun x y => dot (Resolution.diag (read τ x).A)
      (read τ y).a) := by
    unfold dot
    refine Cross.sum (p := fun j x y => (read τ x).A s(j,j) * (read τ y).a j) ?_
    intro j
    exact pair τ (a := .quad s(j,j)) (b := .time j) (show 2 ≤ 3 by decide)
  exact (h1.sub h2).half

lemma cross_shift (i : ι) (j : Fin r) :
    Cross (weight τ κ t r) (centerWt τ i - 1)
      (fun x y => Resolution.lin (matrix τ (read τ x) i) (read τ y).a j) := by
  by_cases h : i = τ
  · subst i
    simp only [matrix_top,centerWt,if_true]
    exact cross_lin _ _
  simp only [matrix_other τ _ h,Resolution.zero_lin,Pi.zero_apply]
  exact .zero

lemma cross_v (i : ι) :
    Cross (weight τ κ t r) (centerWt τ i) (fun x y =>
      (op τ (read τ x) (read τ y)).p.v i - ((read τ x).p.v i + (read τ y).p.v i)) := by
  have h1 : Cross (weight τ κ t r) (centerWt τ i) (fun x y =>
      dot ((read τ x).B i) (read τ y).a) := by
    unfold dot
    refine Cross.sum (p := fun j x y => (read τ x).B i j * (read τ y).a j) ?_
    intro j
    exact pair τ (a := .aff i j) (b := .time j) (by by_cases h : i = τ <;> simp [wt,centerWt,h])
  have h2 : Cross (weight τ κ t r) (centerWt τ i) (fun x y =>
      quad (matrix τ (read τ x) i) (read τ y).a) := by
    by_cases h : i = τ
    · subst i
      simp only [matrix_top,centerWt,if_true]
      exact cross_quad τ
    simp only [matrix_other τ _ h,Resolution.zero_quad]
    exact .zero
  have h3 : Cross (weight τ κ t r) (centerWt τ i) (fun x y =>
      ∑ j, (read τ x).p.tcoord i j * (read τ y).p.s i j) := by
    refine Cross.sum (p := fun j x y => (read τ x).p.tcoord i j * (read τ y).p.s i j) ?_
    intro j
    exact pair τ (a := .tc i j) (b := .s i j) (by by_cases h : i = τ <;> simp [wt,centerWt,h])
  convert (h1.add h2).add h3 using 1
  funext x y
  simp only [op,target,eval,Resolution.ev]
  ring

lemma law (i : Fin (dim κ t r)) :
    Cross (weight τ κ t r) (weight τ κ t r i) (fun x y => join τ x y i - (x i + y i)) := by
  revert i
  refine keys τ (κ := κ) (t := t) (r := r) ?_
  intro s
  have e (x y : Vec (dim κ t r)) :
      join τ x y (key τ s) - (x (key τ s)+y (key τ s)) =
      get (op τ (read τ x) (read τ y)) s - (get (read τ x) s + get (read τ y) s) := by
    rw [join,pack_key,read_get,read_get]
  simp only [e,weight_key]
  cases s with
  | v i => exact cross_v τ i
  | aff i j =>
    simp only [get,op,Pi.add_apply,add_sub_cancel_left]
    exact cross_shift τ i j
  | _ =>
    simp only [get,op,target,eval,Pi.add_apply,sub_self]
    exact .zero

def model (κ : Type) [Fintype κ] (t : ι → ℕ) (r : ℕ) (τ : ι) : Model (dim κ t r) where
  w := weight τ κ t r
  positive i := by unfold weight; rw [wt_eq]; split_ifs <;> decide
  degree i := by unfold weight; rw [wt_eq]; split_ifs <;> decide
  sorted := fun _ _ h => wt_mono τ (order_mono τ κ t r h)
  mul := join τ
  assoc := by intro x y z; simp only [join,read_pack,op_assoc]
  ordered := ordered τ
  law := law τ
  mul_integral := by
    intro x y hx hy
    rw [join,integral_pack]
    exact op_integral τ ((integral_pack τ (read τ x)).mp (by simpa))
      ((integral_pack τ (read τ y)).mp (by simpa))

@[simp] lemma read_mul (x y : Vec (dim κ t r)) :
    read τ ((model κ t r τ).mul x y) = op τ (read τ x) (read τ y) := read_pack _ _

lemma pack_mul (g h : Elt κ t r) :
    (model κ t r τ).mul (pack τ g) (pack τ h) = pack τ (op τ g h) := by
  apply read_inj τ; simp

@[simp] lemma model_weight (s : Slot κ t r) : (model κ t r τ).w (key τ s) = wt τ s :=
  weight_key τ s

#print axioms law
#print axioms model
#print axioms pack_mul
end Cyclic.Sharp.Sparse.Shift
