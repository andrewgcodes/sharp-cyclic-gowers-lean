import U3CoordMetric

/-! Block maps, products and contractions for the simultaneous coordinate norm. -/
noncomputable section
namespace Cyclic.U3.H
open Coord
set_option autoImplicit false
variable {d e N : ℕ}

/-- A one-step estimate passes through the simultaneous chain infimum. -/
lemma map_bound {f : H d → H e} {L : ℝ} (hL : 0 ≤ L)
    (he : ∀ {x y}, EquivMod x y → EquivMod (f x) (f y))
    (hs : ∀ b x, dist (f x) (f (b*x)) ≤ L*‖b‖) (x y : H d) :
    dist (f x) (f y) ≤ L * dist x y := by
  have hc {u v : Vec (3*d)} {r : ℝ}
      (h : (model d).Chain (fun _ => True) u v r) :
      dist (f (read u)) (f (read v)) ≤ L*r := by
    induction h with
    | refl => simp
    | @step v r p b _ ih =>
      rw [mul_add,read_mul]
      apply (dist_triangle _ (f (read v)) _).trans
      exact add_le_add ih (by simpa only [norm_read] using hs (read b) (read v))
    | @back v r p b _ ih =>
      rw [mul_add,read_mul,read_inv]
      apply (dist_triangle _ (f (read v)) _).trans
      refine add_le_add ih ?_
      rw [dist_comm]
      simpa using hs (read b) ((read b)⁻¹ * read v)
  apply le_mul_inf ((model d).costs_nonempty x.pack y.pack) hL
  rintro r ⟨v,hv,hy⟩
  have h : EquivMod (read v) y := by simpa using (equiv_read.mpr hy)
  rw [← dist_congr (.refl _) (he h)]
  simpa using hc hv

lemma contraction {f : H d → H e}
    (hm : ∀ x y, f (x*y) = f x * f y)
    (hz : ∀ x, Lattice x → Lattice (f x))
    (hn : ∀ x, ‖f x‖ ≤ ‖x‖) (x y : H d) : dist (f x) (f y) ≤ dist x y := by
  rw [← one_mul (dist x y)]
  refine map_bound zero_le_one ?_ ?_ x y
  · intro x y h
    obtain ⟨b,hb,rfl⟩ := equiv_iff.mp h
    exact equiv_iff.mpr ⟨_,hz _ hb,(hm x b).symm⟩
  · intro b x
    rw [hm,one_mul]
    exact (dist_step _ _).trans (hn b)

@[simp] lemma left_mul (x y : H (d+e)) : left (x*y) = (left x : H d) * left y := rfl
@[simp] lemma right_mul (x y : H (d+e)) : right (x*y) = (right x : H e) * right y := rfl
@[simp] lemma left_one : left (1 : H (d+e)) = (1 : H d) := rfl
@[simp] lemma right_one : right (1 : H (d+e)) = (1 : H e) := rfl
@[simp] lemma left_inv (x : H (d+e)) : left x⁻¹ = (left x : H d)⁻¹ := rfl
@[simp] lemma right_inv (x : H (d+e)) : right x⁻¹ = (right x : H e)⁻¹ := rfl

@[simp] lemma left_append (x : H d) (y : H e) : left (append x y) = x := by
  ext <;> simp [left,append]
@[simp] lemma right_append (x : H d) (y : H e) : right (append x y) = y := by
  ext <;> simp [right,append]
@[simp] lemma append_left_right (x : H (d+e)) :
    append (left x : H d) (right x : H e) = x := by
  ext i <;> cases i using Fin.addCases <;> simp [append,left,right]

lemma ext_parts {x y : H (d+e)} (hl : (left x : H d) = left y)
    (hr : (right x : H e) = right y) : x = y :=
  (append_left_right x).symm.trans (by rw [hl,hr,append_left_right])

lemma append_mul (x u : H d) (y v : H e) : append x y * append u v = append (x*u) (y*v) := by
  apply ext_parts (d := d) (e := e) <;> simp

@[simp] lemma left_pow (x : H (d+e)) (n : ℕ) : (left (x^n) : H d) = (left x)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,left_mul,ih,pow_succ]
@[simp] lemma right_pow (x : H (d+e)) (n : ℕ) : (right (x^n) : H e) = (right x)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,right_mul,ih,pow_succ]

lemma append_pow (x : H d) (y : H e) (n : ℕ) : (append x y)^n = append (x^n) (y^n) := by
  apply ext_parts (d := d) (e := e) <;> simp

lemma Lattice.left {x : H (d+e)} (h : Lattice x) : Lattice (H.left x : H d) :=
  ⟨fun i => h.1 (i.castAdd e),fun i => h.2.1 (i.castAdd e),fun i => h.2.2 (i.castAdd e)⟩
lemma Lattice.right {x : H (d+e)} (h : Lattice x) : Lattice (H.right x : H e) :=
  ⟨fun i => h.1 (i.natAdd d),fun i => h.2.1 (i.natAdd d),fun i => h.2.2 (i.natAdd d)⟩

lemma Lattice.append {x : H d} {y : H e} (hx : Lattice x) (hy : Lattice y) :
    Lattice (H.append x y) := by
  have aux {a : Vec d} {b : Vec e} (ha : integral a) (hb : integral b) :
      integral (Fin.append a b) := by
    intro i
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact ha i
    | right i => rw [Fin.append_right]; exact hb i
  exact ⟨aux hx.1 hy.1,aux hx.2.1 hy.2.1,aux hx.2.2 hy.2.2⟩

lemma Linear.append {x : H d} {y : H e} (hx : Linear N x) (hy : Linear N y) :
    Linear N (H.append x y) := by rw [Linear,append_pow]; exact Lattice.append hx hy

lemma norm_left (x : H (d+e)) : ‖(left x : H d)‖ ≤ ‖x‖ :=
  norm_le x.nonneg (fun i => x.abs_s (i.castAdd e)) (fun i => x.abs_t (i.castAdd e))
    (fun i => x.abs_z (i.castAdd e))
lemma norm_right (x : H (d+e)) : ‖(right x : H e)‖ ≤ ‖x‖ :=
  norm_le x.nonneg (fun i => x.abs_s (i.natAdd d)) (fun i => x.abs_t (i.natAdd d))
    (fun i => x.abs_z (i.natAdd d))

lemma dist_left (x y : H (d+e)) : dist (left x : H d) (left y) ≤ dist x y :=
  contraction (f := left (d := d) (e := e)) left_mul (fun _ h => h.left) norm_left x y
lemma dist_right (x y : H (d+e)) : dist (right x : H e) (right y) ≤ dist x y :=
  contraction (f := right (d := d) (e := e)) right_mul (fun _ h => h.right) norm_right x y

def block (x : H d) (i : Fin d) : H 1 :=
  ⟨fun _ => x.s i,fun _ => x.t i,fun _ => x.z i⟩
@[simp] lemma mul_block (x y : H d) (i : Fin d) : (x*y).block i = x.block i * y.block i := rfl
@[simp] lemma one_block (i : Fin d) : (1 : H d).block i = 1 := rfl
@[simp] lemma inv_block (x : H d) (i : Fin d) : (x⁻¹).block i = (x.block i)⁻¹ := rfl
@[simp] lemma pow_block (x : H d) (i : Fin d) (n : ℕ) : (x^n).block i = (x.block i)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,mul_block,ih,pow_succ]
lemma Lattice.block {x : H d} (h : Lattice x) (i : Fin d) : Lattice (x.block i) :=
  ⟨fun _ => h.1 i,fun _ => h.2.1 i,fun _ => h.2.2 i⟩
lemma norm_block (x : H d) (i : Fin d) : ‖x.block i‖ ≤ ‖x‖ :=
  norm_le x.nonneg (fun _ => x.abs_s i) (fun _ => x.abs_t i) (fun _ => x.abs_z i)
lemma dist_block (x y : H d) (i : Fin d) : dist (x.block i) (y.block i) ≤ dist x y :=
  contraction (f := fun z => z.block i) (fun _ _ => rfl) (fun _ h => h.block i)
    (fun z => z.norm_block i) x y

#print axioms map_bound
#print axioms dist_left
#print axioms dist_right
#print axioms Linear.append
end Cyclic.U3.H
