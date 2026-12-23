import CoordResolutionBlock

/-! Verification of the universal filtered group law in sorted coordinates. -/
noncomputable section
namespace Cyclic.Coord
set_option autoImplicit false
open Finset
variable {n m : ℕ} {w : Fin n → ℕ} {f g : Vec n → Vec n → ℝ}

namespace Cross
lemma neg (h : Cross w m f) : Cross w m (fun x y => -f x y) := by
  simpa using h.scale (-1)

lemma sub (h : Cross w m f) (k : Cross w m g) : Cross w m (fun x y => f x y - g x y) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma half (h : Cross w m f) : Cross w m (fun x y => f x y / 2) := by
  simpa [div_eq_inv_mul] using h.scale (1/2)

lemma sum {ι : Type} [Fintype ι] {p : ι → Vec n → Vec n → ℝ} (h : ∀ i, Cross w m (p i)) :
    Cross w m (fun x y => ∑ i, p i x y) := by
  classical
  suffices ∀ s : Finset ι, Cross w m (fun x y => ∑ i ∈ s, p i x y) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Cross.zero (w := w) (k := m))
  | insert i s hi ih => simp only [sum_insert hi]; exact (h i).add ih
end Cross

namespace Resolution
variable {d k : ℕ}

def join (x y : Vec (dim d k)) := pack (fun t => (read x t).op (read y t))

@[simp] lemma read_join (x y : Vec (dim d k)) (t : Fin k) :
    read (join x y) t = (read x t).op (read y t) := read_pack _ _

lemma join_assoc (x y z : Vec (dim d k)) : join (join x y) z = join x (join y z) := by
  apply ext_read
  intro t
  simp [Block.assoc]

lemma join_ordered (x y : Vec (dim d k))
    (ho : ∀ i j, x i ≠ 0 → y j ≠ 0 → i ≤ j) : join x y = x + y := by
  funext i
  revert i
  apply all_keys
  intro t s
  rw [join,pack_key,Pi.add_apply,← read_get x,← read_get y]
  by_cases hy : (read y t).x = 0
  · cases s <;> simp [Block.op,Block.get,hy]
  have hxy (s : Slot d) (hs : 0 < rank s) : (read x t).get s = 0 := by
    rw [read_get]
    by_contra h
    apply hy
    funext j
    by_contra hj
    exact (key_lt (t := t) (u := t) (s := .X j) (a := s) hs).not_ge (ho _ _ h hj)
  have ha (r : Fin d) : (read x t).a r = 0 := funext fun p => hxy (.A r p) (by simp [rank])
  have hb (r : Fin d) : (read x t).b r = 0 := funext fun j => hxy (.B r j) (by simp [rank])
  cases s <;> simp [Block.op,Block.get,ha,hb]

lemma join_int {x y : Vec (dim d k)} (hx : integral x) (hy : integral y) :
    integral (join x y) := by
  apply (integer_iff _).mpr
  intro t
  rw [read_join]
  exact ((integer_iff _).mp hx t).op ((integer_iff _).mp hy t)

lemma cross_lin (t : Fin k) (r i : Fin d) :
    Cross (weight d k) 2 (fun x y => lin ((read x t).a r) (read y t).x i) := by
  unfold lin dot
  refine Cross.sum (p := fun j x y => row ((read x t).a r) i j * (read y t).x j) (fun j => ?_)
  simpa only [weight_key,wt,rank] using!
    Cross.pair (w := weight d k) (key t (.A r s(i,j))) (key t (.X j))

lemma cross_dot (t : Fin k) (r : Fin d) :
    Cross (weight d k) 3 (fun x y => dot ((read x t).b r) (read y t).x) := by
  unfold dot
  refine Cross.sum (p := fun j x y => (read x t).b r j * (read y t).x j) (fun j => ?_)
  simpa only [weight_key,wt,rank] using!
    Cross.pair (w := weight d k) (key t (.B r j)) (key t (.X j))

lemma cross_quad (t : Fin k) (r : Fin d) :
    Cross (weight d k) 3 (fun x y => quad ((read x t).a r) (-(read y t).x)) := by
  have hb : Cross (weight d k) 3 (fun x y => dot (lin ((read x t).a r) (read y t).x) (read y t).x) := by
    unfold dot
    refine Cross.sum (p := fun j x y => lin ((read x t).a r) (read y t).x j *
      (read y t).x j) (fun j => ?_)
    simpa only [weight_key,wt,rank, mul_comm (lin _ _ j)] using!
      (cross_lin t r j).right (key t (.X j))
  have hd : Cross (weight d k) 3 (fun x y => dot (diag ((read x t).a r)) (read y t).x) := by
    unfold dot
    refine Cross.sum (p := fun j x y => diag ((read x t).a r) j * (read y t).x j)
      (fun j => ?_)
    exact Cross.mono (by simp [wt,rank]) (Cross.pair (w := weight d k)
      (key t (.A r s(j,j))) (key t (.X j)))
  simpa only [quad,lin_neg,neg_dot,dot_neg,neg_neg,sub_neg_eq_add] using (hb.add hd).half

lemma join_law (d k : ℕ) (i : Fin (dim d k)) :
    Cross (weight d k) (weight d k i) (fun x y => join x y i - (x i + y i)) := by
  revert i
  apply all_keys
  intro t s
  have he (x y : Vec (dim d k)) :
      join x y (key t s) - (x (key t s) + y (key t s)) =
      ((read x t).op (read y t)).get s - ((read x t).get s + (read y t).get s) := by
    simp [join]
  simp only [he,weight_key]
  cases s with
  | X i | A r p =>
    simp only [Block.op,Block.get,Pi.add_apply,sub_self]
    exact Cross.zero
  | B r i =>
    have h (x y : ℝ) : x - y - x = -y := by ring
    simp only [Block.op,Block.get,Pi.sub_apply,Pi.add_apply,h]
    exact (cross_lin t r i).neg
  | C r =>
    have h (a b c e : ℝ) : a+b+c-e-(a+b) = c-e := by ring
    simp only [Block.op,Block.get,h]
    exact (cross_quad t r).sub (cross_dot t r)

def U (d k : ℕ) : Model (dim d k) where
  w := weight d k
  positive _ := le_max_left _ _
  degree i := by
    unfold weight wt
    cases (order d k i).2 <;> simp [rank]
  sorted := fun _ _ h => max_le_max le_rfl (order_mono d k h)
  mul := join
  assoc := join_assoc
  ordered := join_ordered
  law := join_law d k
  mul_integral := join_int

@[simp] lemma read_mul (x y : Vec (dim d k)) (t : Fin k) :
    read ((U d k).mul x y) t = (read x t).op (read y t) := read_join _ _ _

@[simp] lemma read_inv (x : Vec (dim d k)) (t : Fin k) :
    read ((U d k).inv x) t = (read x t).rev := by
  have he : (U d k).inv x = pack (fun j => (read x j).rev) := by
    apply (U d k).inv_unique
    apply ext_read
    intro i
    simp
  rw [he,read_pack]

@[simp] lemma weight_U (t : Fin k) (s : Slot d) : (U d k).w (key t s) = wt s :=
  weight_key _ _

#print axioms U
#print axioms join_law
#print axioms read_inv
end Resolution
end Cyclic.Coord
