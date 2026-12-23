import OrdersUnitsOrbitDefs

/-! Ordered positions for the full translation module of degree at most
the base step. All monomials of maximal degree are included, even
when only one is used to define the orbit. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Trans
open Nil Nil.Bin
open Nil.Quant (Coeff Whole act)
open scoped Classical
set_option autoImplicit false
variable {d : ℕ} (G : Model d) (D : ℕ)

abbrev Slot := Fin d ⊕ Index G
def dim := Fintype.card (Slot G)

lemma dim_le : dim G ≤ d + (d+1)^G.step := by
  unfold dim Slot
  rw [Fintype.card_sum,Fintype.card_fin]
  exact Nat.add_le_add_left (index_card G) _

def wt : Slot G → ℕ
  | .inl i => G.w i
  | .inr a => D - grade G a

def order : Fin (dim G) ≃ Slot G :=
  let e := (Fintype.equivFin (Slot G)).symm
  (Tuple.sort (fun j => wt G D (e j))).trans e

def key (s : Slot G) := (order G D).symm s
def weight (i : Fin (dim G)) := wt G D (order G D i)

lemma sorted : Monotone (weight G D) :=
  Tuple.monotone_sort (fun j => wt G D ((Fintype.equivFin (Slot G)).symm j))

lemma keys {P : Fin (dim G) → Prop} (h : ∀ s, P (key G D s)) : ∀ i, P i := by
  intro i
  simpa [key] using h (order G D i)

@[simp] lemma weight_key (s : Slot G) : weight G D (key G D s) = wt G D s := by
  simp [weight,key]

lemma positive (h : G.step < D) (i) : 1 ≤ weight G D i := by
  revert i
  apply keys
  rintro (j|a) <;> rw [weight_key,wt]
  · exact G.positive j
  have ha : grade G a ≤ G.step := a.property
  omega

lemma degree (h : G.step < D) (i) : weight G D i ≤ D := by
  revert i
  apply keys
  rintro (j|a) <;> rw [weight_key,wt]
  · exact (G.degree j).trans h.le
  exact Nat.sub_le _ _

def base (z : Vec (dim G)) : Vec d := fun i => z (key G D (.inl i))
def coeff (z : Vec (dim G)) : Coeff G := fun a => z (key G D (.inr a))
def pack (x : Vec d) (c : Coeff G) : Vec (dim G) :=
  fun i => Sum.elim x c (order G D i)

@[simp] lemma pack_left (x c i) : pack G D x c (key G D (.inl i)) = x i := by
  simp [pack,key]
@[simp] lemma pack_right (x c a) : pack G D x c (key G D (.inr a)) = c a := by
  simp [pack,key]
@[simp] lemma base_pack (x c) : base G D (pack G D x c) = x := funext (pack_left G D x c)
@[simp] lemma coeff_pack (x c) : coeff G D (pack G D x c) = c := funext (pack_right G D x c)

@[simp] lemma pack_read (z) : pack G D (base G D z) (coeff G D z) = z := by
  funext i
  revert i
  apply keys
  rintro (i|a)
  · rw [pack_left];rfl
  · rw [pack_right];rfl

lemma ext {x y} (hb : base G D x = base G D y) (hc : coeff G D x = coeff G D y) : x = y := by
  calc x = _ := (pack_read G D x).symm
       _ = y := by rw [hb,hc,pack_read]

lemma base_integral {z} (hz : integral z) : integral (base G D z) := fun _ => hz _
lemma coeff_whole {z} (hz : integral z) : Whole G (coeff G D z) := fun _ => hz _

lemma pack_integral {x c} (hx : integral x) (hc : Whole G c) : integral (pack G D x c) := by
  apply keys
  rintro (i|a)
  · rw [pack_left]; exact hx i
  · rw [pack_right]; exact hc _

lemma base_norm (x) : ‖base G D x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => norm_le_pi_norm x _
lemma coeff_bound (x a) : |coeff G D x a| ≤ ‖x‖ := norm_le_pi_norm x _
lemma pack_norm {x : Vec d} {c : Coeff G} {M : ℝ} (hx : ‖x‖ ≤ M) (hc : ∀ i, |c i| ≤ M) :
    ‖pack G D x c‖ ≤ M := by
  apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hx)).mpr
  apply keys
  rintro (i|a)
  · rw [pack_left];exact (norm_le_pi_norm _ i).trans hx
  · rw [pack_right];exact hc _

def op (x y : Vec (dim G)) :=
  pack G D (G.mul (base G D x) (base G D y)) (coeff G D x + act G (base G D x) (coeff G D y))

@[simp] lemma base_op (x y) : base G D (op G D x y) = G.mul (base G D x) (base G D y) :=
  base_pack _ _ _ _
@[simp] lemma coeff_op (x y) : coeff G D (op G D x y) =
    coeff G D x + act G (base G D x) (coeff G D y) := coeff_pack _ _ _ _

lemma op_assoc (x y z) : op G D (op G D x y) z = op G D x (op G D y z) := by
  apply ext G D
  · simp only [base_op,G.assoc]
  · simp only [coeff_op,base_op,Quant.act_add,Quant.act_mul,add_assoc]

@[simp] lemma zero_op (x) : op G D 0 x = x := by
  apply ext G D
  · rw [base_op,show base G D 0 = 0 from rfl,G.zero_mul]
  rw [coeff_op,show base G D 0 = 0 from rfl,show coeff G D 0 = 0 from rfl,Quant.act_zero_base,zero_add]
@[simp] lemma op_zero (x) : op G D x 0 = x := by
  apply ext G D
  · rw [base_op,show base G D 0 = 0 from rfl,G.mul_zero]
  rw [coeff_op,show coeff G D 0 = 0 from rfl,Quant.act_zero,add_zero]

lemma op_integral {x y} (hx : integral x) (hy : integral y) : integral (op G D x y) := by
  have hb := base_integral G D hx
  refine pack_integral G D (G.mul_integral hb (base_integral G D hy)) ?_
  intro a
  obtain ⟨m,hm⟩ := coeff_whole G D hx a
  obtain ⟨n,hn⟩ := Quant.act_whole G hb (coeff_whole G D hy) a
  exact ⟨m+n,by rw [Int.cast_add,Pi.add_apply,hm,hn]⟩

#print axioms op_assoc
#print axioms op_integral
end Cyclic.Orders.Agreement.Trans
end
