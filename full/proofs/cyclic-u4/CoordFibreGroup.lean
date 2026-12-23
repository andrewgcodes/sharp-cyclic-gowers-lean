import CoordFibreCoords

/-! Weighted polynomial laws and the induced coordinate model. -/
noncomputable section
namespace Cyclic.Coord
open Finset
set_option autoImplicit false
variable {d n : ℕ}

lemma Cross.pull {w : Fin d → ℕ} {w' : Fin n → ℕ} {m : ℕ} {f}
    (h : Cross w m f) (e : Fin d → Fin n) (he : ∀ i, w' (e i) = w i) :
    Cross w' m (fun x y => f (x ∘ e) (y ∘ e)) := by
  induction h with
  | zero => exact .zero
  | pair i j => simpa only [he] using! (Cross.pair (w := w') (e i) (e j))
  | left i _ ih => simpa only [he] using! ih.left (e i)
  | right i _ ih => simpa only [he] using! ih.right (e i)
  | scale q _ ih => exact ih.scale q
  | add _ _ ih ig => exact ih.add ig
  | mono h _ ih => exact .mono h ih

namespace Fibre.Base
open Resolution
variable (Y : Base d)

lemma cross_base (i : Fin d) :
    Cross Y.w (Y.G.w i) (fun u v => Y.K (Y.read u).g (Y.read v).g i) :=
  (Control.err_law Y.G i).pull (fun j => Y.key (.base j)) (fun _ => Y.w_key _)

lemma cross_T (i : Fin d) :
    Cross Y.w 2 (fun u v => Y.T (Y.read v).g (Y.read u).D i) := by
  simp only [Y.T_axis]
  refine Cross.sum (p := fun j u v => (Y.read v).g j *
    dot (Y.read u).D (Y.K (axis j 1) (axis i 1))) (fun j => ?_)
  by_cases hj : Y.G.w j = 1
  · simp only [dot,mul_sum]
    refine Cross.sum (p := fun k u v => (Y.read v).g j *
      ((Y.read u).D k * Y.K (axis j 1) (axis i 1) k)) (fun k => ?_)
    have ha (r : Fin d) : integral (axis r 1) := by simpa using axis_int r 1
    obtain ⟨z,hz⟩ := Y.k_integral (ha j) (ha i) k
    have h : Cross Y.w 2 (fun u v => (Y.read u).D k * (Y.read v).g j) := by
      simpa only [w_key,weight,hj] using!
        (Cross.pair (w := Y.w) (Y.key (.linZ k)) (Y.key (.base j)))
    convert h.scale (z:ℚ) using 1
    funext u v
    simp only [Rat.cast_intCast,hz]
    ring
  have he := Y.k_high (Y.G.level_mono (show 2 ≤ Y.G.w j by have := Y.G.positive j; omega)
    (Y.G.axis_level j 1)) (axis i 1)
  simp only [he,dot_zero,mul_zero]
  exact .zero

lemma cross_dot_x (e : Fin d → Id d) {m : ℕ} (he : ∀ i, Y.weight (e i) + 1 ≤ m) :
    Cross Y.w m (fun u v => dot (fun i => u (Y.key (e i))) (Y.x (Y.read v).g)) := by
  unfold dot
  refine Cross.sum (p := fun i u v => u (Y.key (e i)) * Y.x (Y.read v).g i) (fun i => ?_)
  by_cases hi : Y.G.w i = 1
  · simp only [x,hor,if_pos hi]
    exact Cross.mono (by simpa [weight,hi] using he i)
      (Cross.pair (w := Y.w) (Y.key (e i)) (Y.key (.base i)))
  simp only [x,hor,if_neg hi,mul_zero]
  exact .zero

lemma cross_zD : Cross Y.w 3 (fun u v => dot (Y.read v).D (Y.z (Y.read u).g)) := by
  unfold dot
  refine Cross.sum (p := fun i u v => (Y.read v).D i * Y.z (Y.read u).g i) (fun i => ?_)
  by_cases hi : Y.G.w i = 1
  · simp only [z,vert,if_pos hi,mul_zero]
    exact .zero
  simp only [z,vert,if_neg hi]
  have h := Cross.mono (show Y.w (Y.key (.base i)) + Y.w (Y.key (.linZ i)) ≤ 3 by
    rw [w_key,w_key]; exact Nat.add_le_add_right (Y.low i) 1)
    (Cross.pair (w := Y.w) (Y.key (.base i)) (Y.key (.linZ i)))
  simpa only [read,mul_comm] using! h

lemma cross_DK : Cross Y.w 3 (fun u v => dot ((Y.read u).D + (Y.read v).D)
    (Y.K (Y.read u).g (Y.read v).g)) := by
  unfold dot
  refine Cross.sum (p := fun i u v => ((Y.read u).D + (Y.read v).D) i *
    Y.K (Y.read u).g (Y.read v).g i) (fun i => ?_)
  simp only [Pi.add_apply,add_mul]
  have h : Y.w (Y.key (.linZ i)) + Y.G.w i ≤ 3 := by
    rw [w_key]; exact Nat.add_le_add_left (Y.low i) 1
  exact (Cross.mono h ((Y.cross_base i).left (Y.key (.linZ i)))).add
    (Cross.mono h ((Y.cross_base i).right (Y.key (.linZ i))))

lemma cross_A : Cross Y.w 2 (fun u v => dot (Y.read u).A (Y.x (Y.read v).g)) :=
  Y.cross_dot_x Id.a (fun _ => le_rfl)

lemma cross_c : Cross Y.w 3 (fun u v =>
    (Y.op (Y.read u) (Y.read v)).c - ((Y.read u).c+(Y.read v).c)) := by
  have h1 : Cross Y.w 3 (fun u v => (Y.read u).b*(Y.read v).t) :=
    Cross.mono (by simp [weight]) (.pair (Y.key .linT) (Y.key .time))
  have h2 : Cross Y.w 3 (fun u v => dot (Y.read u).B (Y.x (Y.read v).g)) :=
    Y.cross_dot_x Id.linX (fun _ => le_rfl)
  have h3 : Cross Y.w 3 (fun u v => dot (Y.read u).D (Y.x (Y.read v).g)) :=
    Y.cross_dot_x Id.linZ (fun _ => show 2 ≤ 3 by decide)
  have h4 := Cross.mono (show Y.w (Y.key .time) + 2 ≤ 3 by simp [weight])
    (Y.cross_A.right (Y.key .time))
  convert (((((h1.add h2).add h3).add h4).sub Y.cross_zD).sub Y.cross_DK) using 1
  funext u v
  simp only [op,show v (Y.key .time) = (Y.read v).t by rfl]
  ring

lemma law (i : Fin (dim d)) :
    Cross Y.w (Y.w i) (fun u v => Y.join u v i - (u i + v i)) := by
  revert i
  refine Y.all_keys ?_
  intro s
  have e (u v : Vec (dim d)) : Y.join u v (Y.key s) - (u (Y.key s) + v (Y.key s)) =
      (Y.op (Y.read u) (Y.read v)).get s - ((Y.read u).get s + (Y.read v).get s) := by
    simp [join]
  simp only [w_key,e]
  cases s with
  | time | a _ | linZ _ =>
    simp only [Elt.get,op,Pi.add_apply,sub_self]
    exact .zero
  | base i => exact Y.cross_base i
  | unit => exact Y.cross_c
  | linT =>
    simp only [Elt.get,op,add_sub_cancel_left]
    exact Y.cross_A
  | linX i =>
    have h : Cross Y.w 2 (fun u v => (Y.read u).A i * (Y.read v).t) :=
      Cross.mono (by simp [weight]) (.pair (Y.key (.a i)) (Y.key .time))
    rw [weight]
    convert h.add (Y.cross_T i) using 1
    funext u v
    simp only [Elt.get,op,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring

def H : Model (dim d) where
  w := Y.w
  positive i := by unfold w; rw [rank_eq]; split_ifs <;> decide
  degree i := by unfold w; rw [rank_eq]; split_ifs <;> decide
  sorted := fun _ _ h => Y.rank_weight (Y.order_mono h)
  mul := Y.join
  assoc := by intro x y z; simp only [join,read_pack,Y.assoc]
  ordered := Y.ordered
  law := Y.law
  mul_integral := by
    intro u v hu hv
    rw [Y.int_iff,join,read_pack]
    exact Y.op_int _ _ ((Y.int_iff _).mp hu) ((Y.int_iff _).mp hv)

@[simp] lemma read_mul (u v : Vec (dim d)) :
    Y.read (Y.H.mul u v) = Y.op (Y.read u) (Y.read v) := Y.read_pack _

@[simp] lemma H_weight (s : Id d) : Y.H.w (Y.key s) = Y.weight s := Y.w_key s

lemma pack_mul (u v : Elt d) : Y.H.mul (Y.pack u) (Y.pack v) = Y.pack (Y.op u v) := by
  apply Y.read_inj
  simp

#print axioms law
#print axioms H
end Fibre.Base
end Cyclic.Coord
