import OrdersNetworkIndex

/-! The group law on cube coordinates is multiplication at every vertex.
Cross terms retain their original weights. Each unit generator is supported
on its upper face, so the presentation height does not increase. -/

noncomputable section
namespace Cyclic.Orders.Nil.Sampling
open Finset
set_option autoImplicit false

variable {d k : ℕ} (G : Model d) (q : ℕ)

lemma cross_decode {f : Vec d → Vec d → ℝ} (h : Cross G.w k f) (t : Vertex q) :
    Cross (wt G q) k (fun x y => f (decode G q x t) (decode G q y t)) := by
  induction h with
  | zero => exact .zero
  | pair i j =>
    simp only [decode,sum_mul_sum]
    apply Coord.Cross.sum
    intro s
    apply Coord.Cross.sum
    intro u
    by_cases hs : s.val ⊆ t
    · by_cases hu : u.val ⊆ t
      · simp only [mono, if_pos hs, if_pos hu,mul_one]
        simpa only [wt_key] using Coord.Cross.pair (w := wt G q) (key G q i s) (key G q j u)
      · simp only [mono,if_neg hu,mul_zero]; exact .zero
    · simp only [mono,if_neg hs,mul_zero,zero_mul]; exact .zero
  | left i _ ih =>
    simp only [decode, sum_mul]
    apply Coord.Cross.sum
    intro s
    by_cases hs : s.val ⊆ t
    · simp only [mono,if_pos hs,mul_one]
      simpa only [wt_key] using Coord.Cross.left (key G q i s) ih
    · simp only [mono,if_neg hs,mul_zero,zero_mul]; exact .zero
  | right i _ ih =>
    simp only [decode, sum_mul]
    apply Coord.Cross.sum
    intro s
    by_cases hs : s.val ⊆ t
    · simp only [mono,if_pos hs,mul_one]
      simpa only [wt_key] using Coord.Cross.right (key G q i s) ih
    · simp only [mono,if_neg hs,mul_zero,zero_mul]; exact .zero
  | scale r _ ih => exact ih.scale r
  | add _ _ ih ig => exact ih.add ig
  | mono h _ ih => exact ih.mono h

def join (x y : Vec (dim G q)) : Vec (dim G q) :=
  encode G q fun t => G.mul (decode G q x t) (decode G q y t)

lemma decode_join (x y : Vec (dim G q)) (t : Vertex q) :
    decode G q (join G q x y) t = G.mul (decode G q x t) (decode G q y t) :=
  congrFun (decode_encode G q ((decode_cube G q x).mul (decode_cube G q y))) t

lemma join_assoc (x y z : Vec (dim G q)) :
    join G q (join G q x y) z = join G q x (join G q y z) := by
  apply decode_injective
  funext t
  rw [decode_join,decode_join,decode_join,decode_join,G.assoc]

lemma join_ordered (x y : Vec (dim G q))
    (h : ∀ i j, x i ≠ 0 → y j ≠ 0 → i ≤ j) :
    join G q x y = x+y := by
  apply decode_injective
  funext t
  rw [decode_join,decode_add]
  apply G.ordered
  intro i j hi hj
  obtain ⟨s,hs⟩ := nonzero_slot G q x t i hi
  obtain ⟨u,hu⟩ := nonzero_slot G q y t j hj
  exact key_order G q (h _ _ hs hu)

lemma decode_coeff (x : Vec (dim G q)) (i : Fin d) (s : Terms q (G.w i)) :
    coeff s.val (fun t => decode G q x t i) = x (key G q i s) := by
  rw [← encode_key, encode_decode]

lemma join_law (j : Fin (dim G q)) :
    Cross (wt G q) (wt G q j) (fun x y => join G q x y j - (x j + y j)) := by
  revert j
  apply all_keys
  intro i s
  rw [wt_key]
  let f := fun x y t => G.mul (decode G q x t) (decode G q y t) i -
    (decode G q x t i + decode G q y t i)
  have h := coeff_cross (w := wt G q) (k := G.w i) s.val (f := f)
    (fun t => cross_decode G q (G.law i) t)
  have he (x y) : coeff s.val (f x y) =
      join G q x y (key G q i s) - (x (key G q i s) + y (key G q i s)) := by
    change coeff s.val ((fun t => G.mul (decode G q x t) (decode G q y t) i) -
      ((fun t => decode G q x t i) + (fun t => decode G q y t i))) = _
    rw [map_sub,map_add,decode_coeff,decode_coeff,join,encode_key]
  simp_rw [he] at h
  exact h

def cubeModel : Model (dim G q) where
  step := G.step
  w := wt G q
  positive := fun _ => G.positive _
  degree := fun _ => G.degree _
  sorted := wt_sorted G q
  mul := join G q
  assoc := join_assoc G q
  ordered := join_ordered G q
  law := join_law G q
  mul_integral := fun {_ _} hx hy =>
    encode_integral G q fun t => G.mul_integral (decode_integral G q hx t) (decode_integral G q hy t)

@[simp] lemma cubeModel_step : (cubeModel G q).step = G.step := rfl

@[simp] lemma cubeModel_w (i : Fin d) (s : Terms q (G.w i)) :
    (cubeModel G q).w (key G q i s) = G.w i := wt_key G q i s

/-- Vertex evaluation as an actual filtered lattice morphism. -/
def ev (t : Vertex q) : Model.Hom (cubeModel G q) G where
  toFun x := decode G q x t
  mul x y := decode_join G q x y t
  level := by
    intro n x hx i hi
    apply sum_eq_zero
    intro s _
    have h : wt G q (key G q i s) < n := by rw [wt_key]; exact hi
    rw [hx _ h,zero_mul]
  lattice := fun _ hx => decode_integral G q hx t

lemma equiv_iff (x y : Vec (dim G q)) :
    (cubeModel G q).EquivMod x y ↔ ∀ t, G.EquivMod (decode G q x t) (decode G q y t) := by
  refine ⟨fun h t => (ev G q t).equiv h,?_⟩
  intro h
  let U := cubeModel G q
  let z := U.mul (U.inv x) y
  have hz (t : Vertex q) : integral (decode G q z t) := by
    change integral ((ev G q t).toFun ((cubeModel G q).mul ((cubeModel G q).inv x) y))
    rw [Model.Hom.mul,Model.Hom.inv]
    exact h t
  change integral z
  simpa only [encode_decode] using encode_integral G q (f := decode G q z) hz

lemma decode_comm (x y : Vec (dim G q)) (t : Vertex q) :
    decode G q ((cubeModel G q).comm x y) t = G.comm (decode G q x t) (decode G q y t) := by
  change (ev G q t).toFun ((cubeModel G q).comm x y) = _
  rw [Model.comm,Model.Hom.mul,Model.Hom.mul,Model.Hom.inv,Model.Hom.mul]
  rfl

lemma comm_axis (i j : Fin d) (s : Terms q (G.w i)) (u : Terms q (G.w j))
    (l : Fin d) (t : Vertex q) :
    decode G q ((cubeModel G q).comm (axis (key G q i s) 1) (axis (key G q j u) 1)) t l =
      G.comm (axis i 1) (axis j 1) l * mono (s.val ∪ u.val) t := by
  rw [decode_comm, decode_axis, decode_axis]
  by_cases hs : s.val ⊆ t <;> by_cases hu : u.val ⊆ t <;>
    simp [Model.comm,mono,union_subset_iff,hs,hu,-Model.inv_axis]

theorem cube_height {M : ℕ} (h : G.PresentationHeight M) :
    (cubeModel G q).PresentationHeight M := by
  apply all_keys
  intro i s
  apply all_keys
  intro j u
  apply all_keys
  intro l v
  rw [← decode_coeff G q ((cubeModel G q).comm (axis (key G q i s) 1) (axis (key G q j u) 1)) l v]
  simp_rw [comm_axis]
  rw [coeff_mono]
  split
  · exact h i j l
  · simp

#print axioms cubeModel
#print axioms equiv_iff
#print axioms cube_height
end Cyclic.Orders.Nil.Sampling
end
