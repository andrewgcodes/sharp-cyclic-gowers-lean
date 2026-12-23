import OrdersQuotDefs
import OrdersShortRaw

/-! Ordered slots of the paired group. Keep the first point and the
ordinary coordinate difference of the second from the first. A
difference coordinate of old weight j gets weight j−1. -/

noncomputable section
namespace Cyclic.Orders.Nil.Pair
open Finset MeasureTheory
open scoped Classical
set_option autoImplicit false
variable {d k a : ℕ} (G : Model d)

abbrev Hor := {i : Fin d // G.w i = 1}
abbrev Up := {i : Fin d // 2 ≤ G.w i}
abbrev Slot := Fin d ⊕ Up G
def dim := Fintype.card (Slot G)
def wt : Slot G → ℕ
  | .inl i => G.w i
  | .inr i => G.w i.val - 1

def order : Fin (dim G) ≃ Slot G :=
  let e := (Fintype.equivFin (Slot G)).symm
  (Tuple.sort (fun j => wt G (e j))).trans e

def key (u : Slot G) : Fin (dim G) := (order G).symm u
def weight (j : Fin (dim G)) := wt G (order G j)

@[simp] lemma weight_key (u : Slot G) : weight G (key G u) = wt G u := by simp [weight,key]

lemma keys {P : Fin (dim G) → Prop} (hl : ∀ i, P (key G (.inl i)))
    (hr : ∀ i, P (key G (.inr i))) : ∀ j, P j := by
  intro j
  obtain ⟨u,rfl⟩ := (order G).symm.surjective j
  cases u with
  | inl i => exact hl i
  | inr i => exact hr i

lemma sorted : Monotone (weight G) :=
  Tuple.monotone_sort (fun j => wt G ((Fintype.equivFin (Slot G)).symm j))

lemma positive (j : Fin (dim G)) : 1 ≤ weight G j := by
  unfold weight
  cases order G j with
  | inl i => exact G.positive i
  | inr i => exact Nat.le_sub_one_of_lt i.property

lemma degree (j : Fin (dim G)) : weight G j ≤ G.step := by
  unfold weight
  cases order G j with
  | inl i => exact G.degree i
  | inr i => exact (Nat.sub_le _ _).trans (G.degree i.val)

def fstVec {R : Type} (u : Fin (dim G) → R) (i : Fin d) := u (key G (.inl i))

def diffVec {R : Type} [Zero R] (u : Fin (dim G) → R) (i : Fin d) :=
  if h : 2 ≤ G.w i then u (key G (.inr ⟨i,h⟩)) else 0

def sndVec {R : Type} [AddZeroClass R] (u : Fin (dim G) → R) := fstVec G u + diffVec G u

def rawPack {R : Type} [AddGroup R] (x y : Fin d → R) (j : Fin (dim G)) :=
  Sum.elim x (fun i : Up G => y i.val - x i.val) (order G j)

section
variable {R : Type} [AddCommGroup R]
@[simp] lemma pack_base (x y : Fin d → R) (i : Fin d) :
    rawPack G x y (key G (.inl i)) = x i := by simp [rawPack,key]
@[simp] lemma pack_diff (x y : Fin d → R) (i : Up G) :
    rawPack G x y (key G (.inr i)) = y i.val - x i.val := by simp [rawPack,key]

@[simp] lemma first_pack (x y : Fin d → R) : fstVec G (rawPack G x y) = x :=
  funext (pack_base G _ _)

lemma second_pack {x y : Fin d → R} (h : ∀ i, G.w i < 2 → x i = y i) :
    sndVec G (rawPack G x y) = y := by
  funext i
  by_cases hi : 2 ≤ G.w i
  · simp [sndVec,diffVec,hi]
  simp [sndVec,diffVec,hi,h i (lt_of_not_ge hi)]

lemma second_low (u : Fin (dim G) → R) (i : Fin d) (hi : G.w i < 2) :
    sndVec G u i = fstVec G u i := by simp [sndVec,diffVec,not_le.mpr hi]

@[simp] lemma second_up (u : Fin (dim G) → R) (i : Up G) :
    sndVec G u i.val = fstVec G u i.val + u (key G (.inr i)) := by
  simp [sndVec,diffVec,i.property]

@[simp] lemma repack (u : Fin (dim G) → R) :
    rawPack G (fstVec G u) (sndVec G u) = u := by
  funext j
  revert j
  apply keys
  · exact fun _ => pack_base _ _ _ _
  · intro i
    rw [pack_diff,second_up,add_sub_cancel_left]

lemma both_injective {u v : Fin (dim G) → R}
    (h₁ : fstVec G u = fstVec G v) (h₂ : sndVec G u = sndVec G v) : u = v := by
  exact (repack G u).symm.trans ((congrArg₂ (rawPack G) h₁ h₂).trans (repack G v))

end

lemma agreement (u : Vec (dim G)) : G.Agree 2 (fstVec G u) (sndVec G u) :=
  fun i hi => (second_low G u i hi).symm

lemma integral_pack {x y : Vec d} (hx : integral x) (hy : integral y) :
    integral (rawPack G x y) := by
  intro j
  revert j
  apply keys
  · intro i
    rw [pack_base]
    exact hx i
  · intro i
    rw [pack_diff]
    exact (Coord.integral.sub hy hx) i.val

lemma integral_first {u : Vec (dim G)} (hu : integral u) : integral (fstVec G u) :=
  fun _ => hu _

lemma integral_second {u : Vec (dim G)} (hu : integral u) : integral (sndVec G u) := by
  intro i
  by_cases hi : 2 ≤ G.w i
  · rw [second_up G u (⟨i,hi⟩ : Up G)]
    exact Coord.Resolution.IsZ.add (hu _) (hu _)
  rw [second_low G u i (lt_of_not_ge hi)]
  exact hu _

#print axioms repack
#print axioms integral_second
end Cyclic.Orders.Nil.Pair
end
