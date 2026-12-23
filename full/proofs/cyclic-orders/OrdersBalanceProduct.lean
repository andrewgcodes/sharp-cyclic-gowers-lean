import OrdersBalanceDefs
import Mathlib.Data.Prod.Lex

/-!
Finite products of coordinate groups. Sorting by weight and then the
index within the factor preserves the order in each original basis.
-/
noncomputable section
namespace Cyclic.Orders.Nil.Interleaved
set_option autoImplicit false
open Cyclic.Coord (Cross)

variable {ι : Type} [Fintype ι] {d : ι → ℕ} (G : ∀ i, Model (d i))

abbrev Idx (d : ι → ℕ) := Σ i, Fin (d i)
def dim (d : ι → ℕ) := Fintype.card (Idx d)

lemma dim_eq (d : ι → ℕ) : dim d = ∑ i, d i := by
  simp [dim,Idx,Fintype.card_sigma]

def rank (u : Idx d) : ℕ ×ₗ ℕ := toLex ((G u.1).w u.2,u.2.val)

def order : Fin (dim d) ≃ Idx d :=
  let e := (Fintype.equivFin (Idx d)).symm
  (Tuple.sort (fun j => rank G (e j))).trans e

lemma order_mono : Monotone (fun j => rank G (order G j)) :=
  Tuple.monotone_sort (fun j => rank G ((Fintype.equivFin (Idx d)).symm j))

def key (i : ι) (j : Fin (d i)) := (order G).symm ⟨i,j⟩
def weight (k : Fin (dim d)) := (G (order G k).1).w (order G k).2

@[simp] lemma weight_key (i : ι) (j : Fin (d i)) :
    weight G (key G i j) = (G i).w j := by rw [weight,key,Equiv.apply_symm_apply]

lemma weight_mono : Monotone (weight G) := by
  intro j k h
  rcases Prod.Lex.le_iff.mp (order_mono G h) with e|⟨e,_⟩
  · exact e.le
  · exact e.le

lemma key_reflect (i : ι) {j k : Fin (d i)} (h : key G i j ≤ key G i k) : j ≤ k := by
  have hl := order_mono G h
  dsimp only [key] at hl
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at hl
  simp only [rank,Prod.Lex.le_iff,ofLex_toLex] at hl
  exact hl.elim (fun e => ((G i).sorted.reflect_lt e).le) (fun e => e.2)

def pack (p : ∀ i, Vec (d i)) : Vec (dim d) :=
  fun k => p (order G k).1 (order G k).2

def read (x : Vec (dim d)) (i : ι) : Vec (d i) := fun j => x (key G i j)

@[simp] lemma pack_key (p : ∀ i, Vec (d i)) (i : ι) (j : Fin (d i)) :
    pack G p (key G i j) = p i j := by rw [pack,key,Equiv.apply_symm_apply]

@[simp] lemma read_pack (p : ∀ i, Vec (d i)) (i : ι) :
    read G (pack G p) i = p i := funext (pack_key G p i)

lemma all_keys {P : Fin (dim d) → Prop} (h : ∀ i j, P (key G i j)) : ∀ k, P k := by
  intro k
  simpa [key] using h (order G k).1 (order G k).2

lemma ext_read {x y : Vec (dim d)} (h : ∀ i, read G x i = read G y i) : x = y :=
  funext (all_keys G (fun i j => congrFun (h i) j))

lemma integral_iff (x : Vec (dim d)) : integral x ↔ ∀ i, integral (read G x i) :=
  ⟨fun h _ _ => h _,fun h => all_keys G h⟩

lemma cross_read (i : ι) {k : ℕ} {f : Vec (d i) → Vec (d i) → ℝ}
    (h : Cross (G i).w k f) :
    Cross (weight G) k (fun x y => f (read G x i) (read G y i)) := by
  induction h with
  | zero => exact .zero
  | pair j l =>
    simpa only [weight_key] using! Cross.pair (w := weight G) (key G i j) (key G i l)
  | left j _ ih => simpa only [weight_key] using! ih.left (key G i j)
  | right j _ ih => simpa only [weight_key] using! ih.right (key G i j)
  | scale q _ ih => exact ih.scale q
  | add _ _ ih ig => exact ih.add ig
  | mono h _ ih => exact ih.mono h

def join (x y : Vec (dim d)) : Vec (dim d) :=
  pack G (fun i => (G i).mul (read G x i) (read G y i))

@[simp] lemma read_join (x y : Vec (dim d)) (i : ι) :
    read G (join G x y) i = (G i).mul (read G x i) (read G y i) := read_pack G _ _

def model : Model (dim d) where
  step := Finset.univ.sup (fun i => (G i).step)
  w := weight G
  positive k := (G (order G k).1).positive _
  degree k := ((G (order G k).1).degree _).trans
    (Finset.le_sup (f := fun i => (G i).step) (Finset.mem_univ _))
  sorted := weight_mono G
  mul := join G
  assoc x y z := by
    apply ext_read G
    intro i
    simp [Model.assoc]
  ordered x y h := by
    apply ext_read G
    intro i
    rw [read_join,(G i).ordered (read G x i) (read G y i) (fun _ _ a b => key_reflect G i (h _ _ a b))]
    rfl
  law := by
    refine all_keys G ?_
    intro i j
    simp only [weight_key,join,pack_key]
    exact cross_read G i ((G i).law j)
  mul_integral := by
    intro x y hx hy
    apply (integral_iff G _).mpr
    intro i
    rw [read_join]
    exact (G i).mul_integral ((integral_iff G _).mp hx i) ((integral_iff G _).mp hy i)

def projection (i : ι) : Model.Hom (model G) (G i) where
  toFun x := read G x i
  mul x y := read_join G x y i
  level n x hx j hj := hx (key G i j) (by simpa only [model,weight_key])
  lattice x hx := (integral_iff G x).mp hx i

lemma read_inv (x : Vec (dim d)) (i : ι) :
    read G ((model G).inv x) i = (G i).inv (read G x i) :=
  (projection G i).inv x

lemma read_mul (x y : Vec (dim d)) (i : ι) :
    read G ((model G).mul x y) i = (G i).mul (read G x i) (read G y i) :=
  read_join G x y i

lemma equiv_pack {p q : ∀ i, Vec (d i)} (h : ∀ i, (G i).EquivMod (p i) (q i)) :
    (model G).EquivMod (pack G p) (pack G q) := by
  apply (integral_iff G _).mpr
  intro i
  rw [read_mul,read_inv,read_pack,read_pack]
  exact h i

#print axioms model
#print axioms projection
end Cyclic.Orders.Nil.Interleaved
end
