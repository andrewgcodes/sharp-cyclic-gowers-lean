import Mathlib.Topology.Algebra.Polynomial
import OrdersBinExpansion
import OrdersBinDrop
import OrdersPartnersBin
import OrdersCoordGeometry

/-! Right translation in the weighted binomial basis. Evaluation at
the origin reads off every original coordinate from the first row. -/
noncomputable section
namespace Cyclic.Orders.Nil.Bin
open Finset
open scoped Classical Matrix
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

def translated (z : Vec d) (b : Index G) (x : Vec d) := mon b.val (G.mul x z)

lemma expand (z : Vec d) (b : Index G) : Fits G (grade G b) (translated G z b) :=
  expansion (Drop.translated (Form.monomial G b.val) z) b.property

def rho (z : Vec d) : Matrix (Index G) (Index G) ℝ :=
  Matrix.of fun a b => (expand G z b).choose a

lemma column (z : Vec d) (b : Index G) :
    Represents G (translated G z b) (fun a => rho G z a b) :=
  (expand G z b).choose_spec.1

lemma column_mul (z y : Vec d) (b : Index G) :
    Represents G (translated G (G.mul z y) b) (fun a => (rho G z * rho G y) a b) := by
  intro x
  rw [translated,← G.assoc]
  change translated G y b (G.mul x z) = _
  rw [column G y b (G.mul x z)]
  simp only [Matrix.mul_apply,sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  change rho G y t b * translated G z t x = _
  rw [column G z t x,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma rho_mul (z y : Vec d) : rho G (G.mul z y) = rho G z * rho G y := by
  ext a b
  exact congrFun ((column G (G.mul z y) b).unique (column_mul G z y b)) a

lemma delta_col (b : Index G) :
    Represents G (mon b.val) (fun a => if a=b then 1 else 0) := by
  intro x
  simp [ite_mul]

lemma gap {n : ℕ} {z : Vec d} (hz : G.level n z) (a b : Index G)
    (h : grade G b < grade G a+n) :
    rho G z a b = if a=b then 1 else 0 := by
  have hd : Drop G n (grade G b) (fun x => translated G z b x - mon b.val x) :=
    Drop.change (Form.monomial G b.val) hz
  let c := fun a => rho G z a b - (if a=b then 1 else 0)
  have hc : Represents G (fun x => translated G z b x - mon b.val x) c := by
    intro x
    simp only [c,sub_mul,sum_sub_distrib]
    exact congrArg₂ (· - ·) (column G z b x) (delta_col G b x)
  apply sub_eq_zero.mp
  change c a = 0
  by_cases hb : grade G b < n
  · have ht : Represents G (fun x => translated G z b x - mon b.val x) 0 := by
      intro x
      simpa using hd.2 hb x
    exact congrFun (hc.unique ht) a
  obtain ⟨p,hp,hp'⟩ := expansion hd.1 ((Nat.sub_le _ _).trans b.property)
  rw [hc.unique hp]
  exact hp' _ (by omega)

lemma rho_integer {z : Vec d} (hz : integral z) (a b : Index G) : ∃ n : ℤ, rho G z a b = n := by
  apply (column G z b).integral _ a
  intro x hx
  choose t ht using G.mul_integral hx hz
  choose v hv using fun j => Period.bin_int (b.val j) (t j)
  exact ⟨∏ j, v j,by simp only [translated,mon,ht,hv,Int.cast_prod]⟩

lemma rho_cont (a b : Index G) : Continuous fun z => rho G z a b := by
  refine represents_cont (fun z => column G z b) ?_ a
  intro x
  unfold translated mon
  apply continuous_finsetProd
  intro i _
  obtain ⟨p,_,hp⟩ := Period.bin_poly (b.val i)
  simp only [hp]
  exact p.continuous.comp ((continuous_apply i).comp
    (G.continuous_mul.comp (continuous_const.prodMk continuous_id)))

lemma mon_single (i : Fin d) (x : Vec d) : mon (single G i).val x = x i := by
  rw [mon,prod_eq_single i]
  · simp [single]
  · intro j _ h
    simp [single,h]
  · simp

lemma recover (i : Fin d) (z : Vec d) : rho G z (zero G) (single G i) = z i := by
  have h := column G z (single G i) (node (zero G))
  rw [sum_eq_single (zero G)] at h
  · have hn : node (zero G) = 0 := by ext j; simp [node,zero]
    rw [translated,mon_single,hn,G.zero_mul,show (zero G).val = 0 from rfl,mon_zero,mul_one] at h
    exact h.symm
  · intro b _ hb
    rw [mon_node_off hb (by simp [predecessors,zero]),mul_zero]
  · simp

theorem representation : Tri.Rep G (grade G) (rho G) where
  degree b := b.property
  shape z a b h := gap G (G.level_one z) a b (by omega)
  mul := rho_mul G
  lattice _ := rho_integer G
  level n z hz a b hab h := by rw [gap G hz a b h,if_neg (ne_of_apply_ne _ hab.ne)]
  recover i := ⟨zero G,single G i,by simp [grade,zero,single,weight_single]; exact G.positive i,
    fun z => recover G i z⟩
  cont := rho_cont G

#print axioms representation
end Cyclic.Orders.Nil.Bin
end
