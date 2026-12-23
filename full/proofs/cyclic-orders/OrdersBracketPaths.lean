import OrdersBracketMatrix

/-! Row weights along a path are exactly the partial sums of the
generator weights. A zero extension gives each path a unique profile. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open Module Finset
open scoped Classical
set_option autoImplicit false
variable {d e s t B C : ℕ} {G : Model d} {H : Model e}
  {W V : Submodule ℚ (VecQ d)} {b : VecQ d →ₗ[ℚ] ℚ}

namespace Blocks
variable {k : ℕ}
abbrev Row (k : ℕ) := Fin (k+1)
abbrev Profile (k : ℕ) := Fin k → Row k
abbrev Mat (k : ℕ) := Matrix (Row k) (Row k) ℚ

def wt (f : Profile k) : ℕ → ℕ
  | 0 => 0
  | i+1 => if h : i < k then (f ⟨i,h⟩).val else 0

theorem wt_le (f : Profile k) (i : ℕ) : wt f i ≤ k := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i =>
    rw [wt]
    split
    · exact Nat.le_of_lt_succ (Fin.isLt _)
    · exact Nat.zero_le _

def weights (f : Profile k) (i : Row k) := wt f i.val

def total (G : Model d) (xs : List (Fin d)) := (xs.map G.w).sum

theorem length_le_total (G : Model d) (xs : List (Fin d)) : xs.length ≤ total G xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons,total,List.map_cons,List.sum_cons]
    rw [Nat.add_comm]
    exact Nat.add_le_add (G.positive _) ih

theorem total_take (G : Model d) (xs : List (Fin d)) (i : ℕ) :
    total G (xs.take i) ≤ total G xs := by
  have h : total G (xs.take i) + total G (xs.drop i) = total G xs := by
    simp only [total,← List.sum_append,← List.map_append,List.take_append_drop]
  omega

theorem total_succ (G : Model d) (xs : List (Fin d)) {i : ℕ} (hi : i < xs.length) :
    total G (xs.take (i+1)) = total G (xs.take i) + G.w xs[i] := by
  rw [List.take_succ_eq_append_getElem hi]
  simp only [total,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]

def Path (G : Model d) (f : Profile k) (n : ℕ) (xs : List (Fin d)) : Prop :=
  ∀ i (hi : i < xs.length), wt f (n+i) + G.w xs[i] = wt f (n+i+1)

theorem path_cons (G : Model d) (f : Profile k) (n : ℕ) (x : Fin d) (xs : List (Fin d)) :
    Path G f n (x :: xs) ↔ wt f n + G.w x = wt f (n+1) ∧ Path G f (n+1) xs := by
  constructor
  · intro h
    refine ⟨h 0 (by simp),fun i hi => ?_⟩
    simpa only [List.getElem_cons_succ,show n+(i+1) = n+1+i by omega] using
      h (i+1) (Nat.succ_lt_succ hi)
  rintro ⟨h₀,h⟩ (_|i) hi
  · exact h₀
  · rw [List.getElem_cons_succ,show n+(i+1) = n+1+i by omega]
    exact h i (Nat.lt_of_succ_lt_succ hi)

theorem Path.unique {f : Profile k} {xs : List (Fin d)} (h : Path G f 0 xs)
    (i : ℕ) (hi : i ≤ xs.length) : wt f i = total G (xs.take i) := by
  induction i with
  | zero => simp [wt,total]
  | succ i ih =>
    have hi' := Nat.lt_of_succ_le hi
    rw [total_succ _ _ hi',← ih hi'.le]
    simpa only [zero_add] using (h i hi').symm

theorem Path.bound {f : Profile k} {xs : List (Fin d)} (h : Path G f 0 xs) :
    total G xs ≤ k := by
  have := h.unique xs.length le_rfl
  rw [List.take_length] at this
  exact this ▸ wt_le f xs.length

def Tail (f : Profile k) (r : ℕ) := ∀ i : Fin k, r ≤ i.val → (f i).val = 0

def profile (G : Model d) (k : ℕ) (xs : List (Fin d)) : Profile k := fun i =>
  if i.val < xs.length then
    ⟨min k (total G (xs.take (i.val+1))),Nat.lt_succ_of_le (min_le_left _ _)⟩
  else 0

theorem profile_tail (G : Model d) (k : ℕ) (xs : List (Fin d)) :
    Tail (profile G k xs) xs.length := fun i hi => by simp [profile,hi.not_gt]

theorem profile_wt {xs : List (Fin d)} (hx : total G xs ≤ k)
    (i : ℕ) (hi : i ≤ xs.length) :
    wt (profile G k xs) i = total G (xs.take i) := by
  cases i with
  | zero => simp [wt,total]
  | succ i =>
    have ht := Nat.lt_of_succ_le hi
    have hk := ht.trans_le ((length_le_total G xs).trans hx)
    simp [wt,hk,profile,ht,min_eq_right ((total_take G xs (i+1)).trans hx)]

theorem profile_path {xs : List (Fin d)} (hx : total G xs ≤ k) :
    Path G (profile G k xs) 0 xs := by
  intro i hi
  rw [zero_add,profile_wt hx _ hi.le,profile_wt hx _ hi,(total_succ _ _ hi)]

theorem Path.eq_profile {xs : List (Fin d)} {f : Profile k}
    (h : Path G f 0 xs) (ht : Tail f xs.length) : f = profile G k xs := by
  funext i
  apply Fin.ext
  by_cases hi : i.val < xs.length
  · have he := (h.unique (i.val+1) hi).trans (profile_wt h.bound (i.val+1) hi).symm
    simpa [wt,i.isLt] using he
  · exact (ht i (le_of_not_gt hi)).trans (profile_tail G k xs i (le_of_not_gt hi)).symm

def letter (i : Fin d) : VecQ d := Pi.single i 1

theorem letter_layer (G : Model d) (i : Fin d) : letter i ∈ G.layerQ (G.w i) := by
  intro j hj
  exact Pi.single_eq_of_ne (ne_of_apply_ne G.w hj.ne) _

theorem rightWord_weight (G : Model d) (xs : List (Fin d)) :
    G.rightWord (xs.map letter) ∈ G.layerQ (total G xs) := by
  induction xs with
  | nil => simp [rightWord]
  | cons x xs ih =>
    by_cases hx : xs = []
    · simpa [hx,total] using letter_layer G x
    rw [List.map_cons,rightWord_cons _ _ (by simp [hx]),total,List.map_cons,List.sum_cons]
    exact G.bracketQ_layer (letter_layer G x) ih

theorem rightWord_overflow {xs : List (Fin d)} (hx : G.step < total G xs) :
    G.rightWord (xs.map letter) = 0 := by
  have h := G.layerQ_antitone hx (rightWord_weight G xs)
  rwa [layerQ_end,Submodule.mem_bot] at h

#print axioms Path.eq_profile
#print axioms rightWord_overflow
end Blocks
end Cyclic.Orders.Nil.Model
end
