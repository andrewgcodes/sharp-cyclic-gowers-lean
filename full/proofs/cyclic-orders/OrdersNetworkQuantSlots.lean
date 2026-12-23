import OrdersBinRep
import OrdersShortRawModel
import OrdersPartnersCard
import Mathlib.Data.Fin.Tuple.Sort

noncomputable section
namespace Cyclic.Orders.Nil.Quant
open Finset Bin
open scoped Classical BigOperators Matrix
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

abbrev Low := {a : Index G // grade G a < G.step}
abbrev Slot := Fin d ⊕ Low G
abbrev Coeff := Index G → ℝ
def dim := Fintype.card (Slot G)

lemma dim_le : dim G ≤ d + (d+1)^G.step := by
  unfold dim Slot
  rw [Fintype.card_sum,Fintype.card_fin]
  exact Nat.add_le_add_left ((Fintype.card_le_of_injective
    (fun a : Low G => a.val) Subtype.val_injective).trans (index_card G)) _

def wt : Slot G → ℕ
  | .inl i => G.w i
  | .inr a => G.step - grade G a.val

def order : Fin (dim G) ≃ Slot G :=
  let e := (Fintype.equivFin (Slot G)).symm
  (Tuple.sort (fun j => wt G (e j))).trans e

def key (s : Slot G) := (order G).symm s
def weight (i : Fin (dim G)) := wt G (order G i)

lemma sorted : Monotone (weight G) :=
  Tuple.monotone_sort (fun j => wt G ((Fintype.equivFin (Slot G)).symm j))

lemma keys {P : Fin (dim G) → Prop} (h : ∀ s, P (key G s)) : ∀ i, P i := by
  intro i
  simpa [key] using h (order G i)

@[simp] lemma weight_key (s : Slot G) : weight G (key G s) = wt G s := by
  simp [weight,key]

lemma positive (i) : 1 ≤ weight G i := by
  revert i
  apply keys
  rintro (j|a) <;> rw [weight_key,wt]
  · exact G.positive j
  · have := a.property
    omega

lemma degree (i) : weight G i ≤ G.step := by
  revert i
  apply keys
  rintro (j|a) <;> rw [weight_key,wt]
  · exact G.degree j
  · exact Nat.sub_le _ _

def Small (c : Coeff G) := ∀ a, ¬grade G a < G.step → c a = 0
def base (z : Vec (dim G)) : Vec d := fun i => z (key G (.inl i))
def coeff (z : Vec (dim G)) : Coeff G := fun a =>
  if h : grade G a < G.step then z (key G (.inr ⟨a,h⟩)) else 0
def pack (x : Vec d) (c : Coeff G) : Vec (dim G) :=
  fun i => Sum.elim x (fun a : Low G => c a.val) (order G i)

@[simp] lemma pack_left (x c i) : pack G x c (key G (.inl i)) = x i := by
  simp [pack,key]
@[simp] lemma pack_right (x c a) : pack G x c (key G (.inr a)) = c a.val := by
  simp [pack,key]
@[simp] lemma base_pack (x c) : base G (pack G x c) = x := funext (pack_left G x c)

lemma coeff_pack (x) {c} (hc : Small G c) : coeff G (pack G x c) = c := by
  funext a
  by_cases h : grade G a < G.step
  · rw [coeff,dif_pos h,pack_right]
  · rw [coeff,dif_neg h,hc a h]

@[simp] lemma coeff_low (z) (a : Low G) :
    coeff G z a.val = z (key G (.inr a)) := dif_pos a.property

@[simp] lemma pack_read (z) : pack G (base G z) (coeff G z) = z := by
  funext i
  revert i
  apply keys
  rintro (i|a)
  · rw [pack_left]; rfl
  · rw [pack_right,coeff_low]

lemma small (z) : Small G (coeff G z) := fun _ h => dif_neg h

lemma ext {x y} (hb : base G x = base G y) (hc : coeff G x = coeff G y) : x = y := by
  calc x = _ := (pack_read G x).symm
       _ = y := by rw [hb,hc,pack_read]

@[simp] lemma base_zero : base G 0 = 0 := rfl
@[simp] lemma coeff_zero : coeff G 0 = 0 := by
  funext a
  simp [coeff]

lemma base_integral {z} (hz : integral z) : integral (base G z) := fun _ => hz _

def Whole (c : Coeff G) := ∀ a, ∃ n : ℤ, c a = (n:ℝ)
lemma coeff_whole {z} (hz : integral z) : Whole G (coeff G z) := by
  intro a
  unfold coeff
  split
  · exact hz _
  · exact ⟨0,by simp⟩

lemma pack_integral {x c} (hx : integral x) (hc : Whole G c) : integral (pack G x c) := by
  apply keys
  rintro (i|a)
  · rw [pack_left]; exact hx i
  · rw [pack_right]; exact hc _

#print axioms dim_le
#print axioms pack_read

end Cyclic.Orders.Nil.Quant
end
