import ControlPeriodJet

/-! Sorting the coefficient slots by shifted weight, breaking ties in
the original basis order. Only the existing nonzero layers are stored. -/
noncomputable section
namespace Cyclic.Control.Period
open Coord
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

abbrev Layer (G : Model d) (j : ℕ) := {i : Fin d // j ≤ G.w i}

inductive Slot (G : Model d)
  | T
  | A (i : Fin d)
  | B (i : Layer G 2)
  | C (i : Layer G 3)
  deriving Fintype, DecidableEq

def dim : ℕ := Fintype.card (Slot G)

lemma dim_bound : dim G ≤ 1 + 3*d := by
  have h (j : ℕ) : Fintype.card (Layer G j) ≤ d :=
    (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)
  rw [dim,← Fintype.card_congr (Slot.proxyTypeEquiv G)]
  simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
  have := h 2
  have := h 3
  omega

variable {G}

def wt : Slot G → ℕ
  | .T => 1
  | .A i => G.w i
  | .B i => G.w i - 1
  | .C _ => 1

def tie : Slot G → ℕ
  | .T => 0
  | .A i => i.val + 1
  | .B i => i.val.val + 1
  | .C i => i.val.val + 1

def rank (s : Slot G) := toLex (wt s,tie s)

lemma wt_pos (s : Slot G) : 1 ≤ wt s := by
  cases s with
  | T | C _ => exact le_rfl
  | A i => exact G.positive i
  | B i => exact Nat.le_sub_one_of_lt i.property

lemma wt_bound (s : Slot G) : wt s ≤ 3 := by
  cases s with
  | T | C _ => exact (by decide : 1 ≤ 3)
  | A i => exact G.degree i
  | B i => exact (Nat.sub_le _ _).trans (G.degree _)

variable (G)

def order : Fin (dim G) ≃ Slot G :=
  let e := (Fintype.equivFin (Slot G)).symm
  (Tuple.sort (fun i => rank (e i))).trans e

def key (s : Slot G) := (order G).symm s
def weight (i : Fin (dim G)) := wt (order G i)

lemma ordered_rank : Monotone (fun i => rank (order G i)) :=
  Tuple.monotone_sort (fun i => rank ((Fintype.equivFin (Slot G)).symm i))

lemma ordered_weight : Monotone (weight G) := by
  intro i j h
  rcases Prod.Lex.le_iff.mp (ordered_rank G h) with hh|hh
  · exact hh.le
  exact hh.1.le

@[simp] lemma weight_key (s : Slot G) : weight G (key G s) = wt s := by simp [weight,key]

lemma key_lt {s r : Slot G}
    (h : wt s < wt r ∨ wt s = wt r ∧ tie s < tie r) : key G s < key G r := by
  by_contra! he
  have hi : rank r ≤ rank s := by simpa [key] using ordered_rank G he
  exact (Prod.Lex.lt_iff.mpr h).not_ge hi

lemma key_time (s : Slot G) (hs : s ≠ .T) : key G .T < key G s := by
  apply key_lt G
  rcases (wt_pos s).eq_or_lt with h|h
  · right
    refine ⟨h,?_⟩
    cases s with
    | T => exact (hs rfl).elim
    | A _ | B _ | C _ => exact Nat.zero_lt_succ _
  exact Or.inl h

lemma key_A {i j : Fin d} (h : i < j) : key G (.A i) < key G (.A j) := by
  apply key_lt G
  rcases (G.sorted h.le).eq_or_lt with he|he
  · exact Or.inr ⟨he,Nat.succ_lt_succ h⟩
  exact Or.inl he

lemma key_AB {i : Fin d} (hi : G.w i < 2) (j : Layer G 2) :
    key G (.A i) < key G (.B j) := by
  have hj := j.property
  have hij : i < j.val := by
    by_contra! h
    exact hi.not_ge (hj.trans (G.sorted h))
  apply key_lt G
  simp only [wt,tie]
  omega

variable {G}

def Jet.get (p : Jet G) : Slot G → ℝ
  | .T => p.t
  | .A i => p.a i
  | .B i => p.b i
  | .C i => p.c i

def pack (p : Jet G) : Vec (dim G) := fun i => p.get (order G i)

variable (G)

def read (x : Vec (dim G)) : Jet G where
  t := x (key G .T)
  a := fun i => x (key G (.A i))
  b := fun i => if h : 2 ≤ G.w i then x (key G (.B ⟨i,h⟩)) else 0
  c := fun i => if h : 3 ≤ G.w i then x (key G (.C ⟨i,h⟩)) else 0
  hb _ hi := dif_neg (not_le.mpr hi)
  hc _ hi := dif_neg (not_le.mpr hi)

variable {G}

@[simp] lemma pack_key (p : Jet G) (s : Slot G) : pack p (key G s) = p.get s := by
  simp [key,pack]

@[simp] lemma read_get (x : Vec (dim G)) (s : Slot G) :
    (read G x).get s = x (key G s) := by
  cases s with
  | T | A _ => rfl
  | B i => exact dif_pos i.property
  | C i => exact dif_pos i.property

@[simp] lemma read_pack (p : Jet G) : read G (pack p) = p := by
  apply Jet.ext
  · exact pack_key p .T
  · exact funext fun i => pack_key p (.A i)
  · ext i
    by_cases h : 2 ≤ G.w i
    · simp only [read, dif_pos h]
      exact pack_key p (.B ⟨i,h⟩)
    simp only [read,dif_neg h,p.hb i (not_le.mp h)]
  · ext i
    by_cases h : 3 ≤ G.w i
    · simp only [read, dif_pos h]
      exact pack_key p (.C ⟨i,h⟩)
    simp only [read,dif_neg h,p.hc i (not_le.mp h)]

variable (G)

@[simp] lemma pack_read (x : Vec (dim G)) : pack (read G x) = x := by
  ext i
  simp [pack,key]

lemma ext_read {x y : Vec (dim G)} (h : read G x = read G y) : x = y :=
  (pack_read G x).symm.trans ((congrArg pack h).trans (pack_read G y))

lemma all_keys {P : Fin (dim G) → Prop} (h : ∀ s, P (key G s)) : ∀ i, P i :=
  (order G).symm.surjective.forall.mpr h

lemma integer_read (x : Vec (dim G)) : integral x ↔ (read G x).Integer := by
  constructor
  · intro h
    refine ⟨h _,fun _ => h _,fun i => ?_,fun i => ?_⟩
    · by_cases hi : 2 ≤ G.w i
      · simp only [read,dif_pos hi]
        exact h _
      exact ⟨0,by simp [read,hi]⟩
    by_cases hi : 3 ≤ G.w i
    · simp only [read,dif_pos hi]
      exact h _
    exact ⟨0,by simp [read,hi]⟩
  intro h
  unfold integral
  refine all_keys G ?_
  intro s
  rw [← read_get x s]
  cases s with
  | T => exact h.t
  | A i => exact h.a i
  | B i => exact h.b i
  | C i => exact h.c i

#print axioms dim_bound
#print axioms ordered_weight
#print axioms read_pack
#print axioms integer_read
end Cyclic.Control.Period
