import OrdersBracketCorner

/-! Keep precisely the nonempty, strictly increasing lists of row
weights following the initial zero. They inject into the subsets of
the positive integers up to the step. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open Module Finset
open scoped Classical
set_option autoImplicit false
variable {d e s t B C : ℕ} {G : Model d} {H : Model e}
  {W V : Submodule ℚ (VecQ d)} {b : VecQ d →ₗ[ℚ] ℚ}

namespace Blocks
open Tensor
variable {k : ℕ}

def Valid (r : ℕ) (f : Profile k) :=
  1 ≤ r ∧ StrictMono (fun i : Row r => wt f i.val) ∧ Tail f r

abbrev Shape (k : ℕ) := {p : Row k × Profile k // Valid p.1.val p.2}

namespace Shape
abbrev len (s : Shape k) : ℕ := s.val.1.val
abbrev prof (s : Shape k) : Profile k := s.val.2
abbrev row (s : Shape k) (i : Row s.len) := wt s.prof i.val

theorem len_le (s : Shape k) : s.len ≤ k := Nat.le_of_lt_succ s.val.1.isLt
theorem len_pos (s : Shape k) : 1 ≤ s.len := s.property.1
theorem row_strict (s : Shape k) : StrictMono s.row := s.property.2.1
theorem tail (s : Shape k) : Tail s.prof s.len := s.property.2.2

theorem row_pos (s : Shape k) (i : Fin s.len) : 0 < wt s.prof (i.val+1) :=
  s.row_strict (show (0 : Row s.len) < i.succ from Fin.succ_pos _)

def values (s : Shape k) (i : Fin s.len) : Fin k :=
  ⟨wt s.prof (i.val+1)-1,by have := s.row_pos i; have := wt_le s.prof (i.val+1); omega⟩

theorem values_strict (s : Shape k) : StrictMono s.values := by
  intro i j hij
  apply Fin.lt_def.mpr
  have h : wt s.prof (i.val+1) < wt s.prof (j.val+1) :=
    s.row_strict (show i.succ < j.succ from Fin.succ_lt_succ_iff.mpr hij)
  change wt _ _ - 1 < wt _ _ - 1
  have := s.row_pos i
  omega

def points (s : Shape k) := Finset.univ.image s.values

theorem points_card (s : Shape k) : s.points.card = s.len := by
  rw [points,Finset.card_image_of_injective _ s.values_strict.injective,card_univ,
    Fintype.card_fin]

theorem eq_of_points {s t : Shape k} (h : s.points = t.points) : s = t := by
  have he : s.len = t.len := s.points_card.symm.trans ((congrArg Finset.card h).trans t.points_card)
  rcases s with ⟨⟨n,f⟩,hf⟩
  rcases t with ⟨⟨m,g⟩,hg⟩
  change n.val = m.val at he
  obtain rfl := Fin.ext he
  let s : Shape k := ⟨(n,f),hf⟩
  let t : Shape k := ⟨(n,g),hg⟩
  have heq : s.values = t.values := by
    apply s.values_strict.range_inj t.values_strict |>.mp
    rw [← Set.image_univ,← Set.image_univ]
    simpa only [points,Finset.coe_image,Finset.coe_univ] using
      congrArg (fun u : Finset (Fin k) => (u : Set (Fin k))) (show s.points = t.points from h)
  suffices f = g by subst g; rfl
  funext i
  apply Fin.ext
  by_cases hi : i.val < n.val
  · let j : Fin n.val := ⟨i.val,hi⟩
    have hp : 0 < wt f (i.val+1) := s.row_pos j
    have hq : 0 < wt g (i.val+1) := t.row_pos j
    have hab : wt f (i.val+1)-1 = wt g (i.val+1)-1 :=
      congrArg Fin.val (congrFun heq j)
    simpa [wt,i.isLt] using (show wt f (i.val+1) = wt g (i.val+1) by omega)
  exact (hf.2.2 i (le_of_not_gt hi)).trans (hg.2.2 i (le_of_not_gt hi)).symm

theorem card_le (k : ℕ) : Fintype.card (Shape k) ≤ 2^k := by
  simpa using Fintype.card_le_of_injective (points (k := k)) (fun _ _ => eq_of_points)

def first (hk : 1 ≤ k) : Shape k :=
  ⟨(⟨1,by omega⟩, fun i => if i.val = 0 then ⟨1,by omega⟩ else 0),
    le_rfl,by
      intro (i : Row 1) (j : Row 1) hij
      have h₁ : i.val < j.val := hij
      have h₂ : j.val < 2 := j.isLt
      have hi : i.val = 0 := by omega
      have hj : j.val = 1 := by omega
      simp [hi,hj,wt,show 0 < k from hk]
    ,fun i hi => by change 1 ≤ i.val at hi; simp [show i.val ≠ 0 by omega]⟩

def ofList (G : Model d) {xs : List (Fin d)} (hx : xs ≠ []) (hb : total G xs ≤ k) :
    Shape k := by
  have hl := (length_le_total G xs).trans hb
  refine ⟨(⟨xs.length,Nat.lt_succ_of_le hl⟩,profile G k xs),
    List.length_pos_iff.mpr hx,?_,profile_tail G k xs⟩
  change StrictMono (fun i : Row xs.length => wt (profile G k xs) i.val)
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  have h := profile_path hb i.val i.isLt
  simp only [zero_add] at h
  change wt _ i.val < wt _ (i.val+1)
  rw [← h]
  exact Nat.lt_add_of_pos_right (G.positive _)

theorem eq_of_path (s : Shape k) {xs : List (Fin d)} (hx : xs ≠ [])
    (hb : total G xs ≤ k) (hs : s.len = xs.length) (hp : Path G s.prof 0 xs) :
    s = ofList G hx hb := by
  apply Subtype.ext
  exact Prod.ext (Fin.ext hs) (hp.eq_profile (hs ▸ s.tail))

def tip (r : ℕ) (s : Shape k) : Mat s.len →ₗ[ℚ] ℚ :=
  if s.len = r then Matrix.entryLinearMap ℚ ℚ 0 (Fin.last s.len) else 0

theorem tip_prod (G : Model d) (u : Factors d) (r : ℕ) (s : Shape k)
    (xs : List (Fin d)) :
    tip r s (xs.map (edge G s.len u s.prof)).prod =
      if s.len = xs.length ∧ Path G s.prof 0 xs then coeff r u (xs.map letter) else 0 := by
  by_cases hr : s.len = r
  · rw [tip,if_pos hr,Matrix.entryLinearMap_apply,edge_prod]
    simp only [Fin.val_last,Fin.val_zero,zero_add]
    split
    · next h => simp [coeff,← h.1,hr]
    · rfl
  rw [tip,if_neg hr,LinearMap.zero_apply]
  split
  · next h => simp [coeff,← h.1,hr]
  · rfl

theorem tip_sum (G : Model d) (u : Factors d) (k r : ℕ)
    (xs : List (Fin d)) (hx : xs ≠ []) :
    (∑ s : Shape k, tip r s (xs.map (edge G s.len u s.prof)).prod) =
      if total G xs ≤ k then coeff r u (xs.map letter) else 0 := by
  simp only [tip_prod]
  by_cases hb : total G xs ≤ k
  · rw [if_pos hb,sum_eq_single (ofList G hx hb)]
    · exact if_pos ⟨rfl,profile_path hb⟩
    · intro s _ hs
      exact if_neg fun h => hs (s.eq_of_path hx hb h.1 h.2)
    · simp
  rw [if_neg hb]
  exact sum_eq_zero fun _ _ => if_neg fun h => hb h.2.bound

#print axioms card_le
#print axioms tip_sum
end Shape
end Blocks
end Cyclic.Orders.Nil.Model
end
