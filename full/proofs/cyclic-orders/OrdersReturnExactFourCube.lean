import OrdersReturnExactFourCS
import OrdersGowersExactFourTone

/-! Recenter the surviving real factor while keeping the old step pair
as the common base of the phase difference. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Test
open Finset Gowers
open Cube (pr pr_mono)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
namespace Diagonal
variable {X H : Type} [Fintype X] [Nonempty X] [AddCommGroup H] [Fintype H] {p m : ℕ}


abbrev Space (p : ℕ) := Index p × ZMod p

def box (f : ZMod p → ℝ) (a : Index p) (x : ZMod p) :=
  f x * f (x+a.2) * (f (x+a.1) * f (x+a.1+a.2))

lemma face_two (f : ZMod p → ℝ) (a : Index p) (x : ZMod p) :
    faceFn f ![a.1,a.2] x = box f a x := by
  have he : ![a.1,a.2] = (Fin.cons a.1 (Fin.cons a.2 Fin.elim0) : Fin 2 → ZMod p) := by
    funext i
    fin_cases i <;> rfl
  rw [he,faceFn,prod_vertices_succ]
  simp only [vertex_cons,vertex_cons_insert]
  rw [prod_vertices_succ,prod_vertices_succ]
  simp only [vertex_cons,vertex_cons_insert]
  have h0 : (univ : Finset (Finset (Fin 0))) = {∅} :=
    Finset.ext fun w => by rw [mem_singleton]; exact iff_of_true (mem_univ _) (Subsingleton.elim _ _)
  simp only [h0,prod_singleton,vertex_empty,box]

def doubled (f : ZMod p → ℝ) (t x : ZMod p) := f x * f (x+t)

lemma doubled_unit {f : ZMod p → ℝ} (h : Glue.unit f) (t : ZMod p) :
    Glue.unit (doubled f t) := by
  intro x
  rw [doubled,abs_mul]
  exact mul_le_one₀ (h _) (abs_nonneg _) (h _)

lemma doubled_box (f : ZMod p → ℝ) (t : ZMod p) (a : Index p) (x : ZMod p) :
    box (doubled f t) a x = faceFn f ![a.1,a.2] x * faceFn f ![a.1,a.2] (x+t) := by
  rw [face_two,face_two]
  simp only [box,doubled,add_right_comm x t a.1,add_right_comm x t a.2,
    add_right_comm (x+a.1) t a.2]
  ring

def summand (V : Index p → Form m) (l : Vec m) (f : ZMod p → ℝ) (z : Space p) :=
  (box f z.1 z.2 : ℂ) * e (-V z.1 l)

def factor (V : Index p → Form m) (l : Vec m) (f : ZMod p → ℝ)
    (L : Space p →+ ZMod p) (z : Space p) := (f (L z) : ℂ) * e (-V z.1 l)

lemma difference (V : Index p → Form m) (l : Vec m) (f : ZMod p → ℝ)
    (L : Space p →+ ZMod p) (x y z : Space p) :
    delta y (delta x (factor V l f L)) z =
      (box f (L x,L y) (L z):ℂ) * e (-diff V z.1 x.1 y.1 l) := by
  simp only [delta,factor,map_mul,Complex.conj_ofReal,
    ← e_neg,neg_neg,Prod.fst_add,map_add,box,Complex.ofReal_mul,diff,
    LinearMap.add_apply,LinearMap.sub_apply]
  rw [add_right_comm (L z) (L y),add_right_comm z.1 y.1]
  rw [show -(V z.1 l - V (z.1+x.1) l - V (z.1+y.1) l + V (z.1+x.1+y.1) l) =
    -V z.1 l + V (z.1+x.1) l + V (z.1+y.1) l + -V (z.1+x.1+y.1) l by ring]
  rw [exp_add,exp_add,exp_add]
  ring

variable [NeZero p]
def raw (V : Index p → Form m) (l : Vec m) (f : ZMod p → ℝ) : ℝ :=
  (𝔼 z, summand V l f z).re

lemma raw_eq (V : Index p → Form m) (l : Vec m) (f : ZMod p → ℝ) :
    raw V l f = 𝔼 s, (𝔼 x, summand V l f (s,x)).re := by
  rw [raw,expect_prod,Complex.re_expect]

lemma mean_eq (γ : Fin m → ZMod p) (w f : ZMod p → ℝ) (V : Index p → Form m) :
    mean γ w f V = 𝔼 y, w y * raw V (vec γ y) (doubled f y) := by
  simp only [mean,bias,Complex.re_expect,Complex.re_ofReal_mul]
  rw [expect_comm]
  refine expect_congr rfl fun y _ => ?_
  rw [raw_eq,mul_expect]
  refine expect_congr rfl fun h _ => ?_
  simp only [summand,doubled_box,autocorrR,Complex.re_expect,Complex.re_ofReal_mul,expect_mul]

lemma local_step (V : Index p → Form m) (l : Vec m) (f : ZMod p → ℝ)
    (L : Space p →+ ZMod p) (r s : ZMod p →+ Space p)
    (hL : ∀ z : Index p, ∀ x, L (z,x) = x + L (z,0))
    (hr : ∀ a, L (r a) = a) (hs : ∀ b, L (s b) = b)
    (g h : Space p → ℂ) (hg : ∀ z, ‖g z‖ ≤ 1) (hh : ∀ z, ‖h z‖ ≤ 1)
    (gr : ∀ z a, g (z+r a) = g z) (ht : ∀ z b, h (z+s b) = h z)
    (he : ∀ z, summand V l f z = factor V l f L z * h z * g z) :
    raw V l f ^ 4 ≤ 𝔼 z, raw (fun a => diff V z (r a.1).1 (s a.2).1) l f := by
  rw [raw]
  simp only [he]
  apply (twice r s (factor V l f L) g h hg hh gr ht).trans_eq
  simp only [difference,hr,hs]
  have inner (a b : ZMod p) :
      (𝔼 z : Space p, (box f (a,b) (L z) : ℂ) * e (-diff V z.1 (r a).1 (s b).1 l)).re =
      𝔼 v : Index p, (𝔼 x, summand (fun u => diff V v (r u.1).1 (s u.2).1) l f ((a,b),x)).re := by
    rw [expect_prod,Complex.re_expect]
    refine expect_congr rfl fun v _ => congrArg Complex.re ?_
    exact Fintype.expect_equiv (Equiv.addRight (L (v,0))) _ _ fun x => by
      simp only [summand,Equiv.coe_addRight]
      rw [hL]
  simp only [inner]
  have swap (f : ZMod p → ZMod p → Index p → ℝ) :
      (𝔼 a, 𝔼 b, 𝔼 v, f a b v) = 𝔼 v, 𝔼 a : Index p, f a.1 a.2 v := by
    conv_rhs => arg 2; ext v; rw [← univ_product_univ,expect_product]
    rw [expect_comm (f := fun v a => 𝔼 b, f a b v)]
    exact expect_congr rfl fun a _ => expect_comm _ _ _
  rw [swap]
  exact expect_congr rfl fun v _ => (raw_eq _ _ _).symm

#print axioms local_step
#print axioms mean_eq
end Diagonal
end Cyclic.Orders.NearFour.Exact.Test
end
